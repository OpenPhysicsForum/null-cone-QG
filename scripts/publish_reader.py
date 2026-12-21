#!/usr/bin/env python3
"""Check the reader offline. After pushing main, publish with --apply HOST."""

import argparse
import base64
import hashlib
import http.client
import inspect
import json
import os
from pathlib import Path
import re
import shlex
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parents[1]
PAGE = 'docs/claim-circuit.html'
LOCK = 'docs/reader/lock.json'
CADDY = ROOT.parent / 'OpenPhysicsWebsite/Profile/deploy/openphysics.caddy'
DOMAIN = 'openphysicsforum.com'


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def script_pin(page):
    html = page.decode('utf-8').replace('\r\n', '\n').replace('\r', '\n')
    scripts = re.findall(r'<script>(.*?)</script>', html, re.S | re.I)
    require(len(scripts) == len(re.findall(r'<script\b', html, re.I)) == 1,
            'Expected one inline reader script')
    return 'sha256-' + base64.b64encode(hashlib.sha256(scripts[0].encode()).digest()).decode()


def route(config):
    """Find the single script hash inside the named static reader handler."""
    require(config.count('@nullCone') == 2, 'Expected one @nullCone route')
    block = re.search(r'(?ms)^([ \t]*)@nullCone path (/papers/null-cone-[a-f0-9]+\.html)\n'
                      r'\1handle @nullCone \{\n(.*?)^\1\}', config)
    require(block and 'root * /opt/openphysics/reads' in block[3], 'Unexpected reader handler')
    headers = re.findall(r'Content-Security-Policy "([^"\n]+)"', block[3])
    require(len(headers) == 1, 'Expected one reader CSP')
    pins = re.findall(r"(?:^|;)\s*script-src '(sha256-[a-zA-Z0-9+/]{43}=)'(?=;|$)", headers[0])
    require(len(pins) == 1 and headers[0].count('script-src') == 1, 'Unexpected script policy')
    return block[2], headers[0], pins[0], block.span(3)


def check_pushed(page, lock):
    def git(*args):
        return subprocess.check_output(['git', *args], cwd=ROOT)

    ref = 'refs/heads/main'
    head, branch = git('ls-remote', '--exit-code', 'origin', ref).decode().split()
    require(branch == ref and re.fullmatch('[0-9a-f]{40}', head), 'Unexpected origin main ref')
    for file, expected in ((PAGE, page), (LOCK, lock)):
        require(git('show', f'{head}:{file}') == expected, f'{file} differs from origin main')
    subprocess.run([sys.executable, "-B", "scripts/reader.py", "check", "--tree", head],
                   cwd=ROOT, check=True)
    print(f'Checked origin main {head}')


def live(path, policy):
    conn = http.client.HTTPSConnection(DOMAIN, timeout=20)
    try:
        # Identify the release verifier so the CDN serves the unmodified artifact.
        conn.request('GET', path, headers={'Cache-Control': 'no-cache',
                    'User-Agent': 'OpenPhysicsReader/1.0', 'Accept': '*/*'})
        response = conn.getresponse()
        require(response.status == 200, f'Reader returned HTTP {response.status}')
        require(response.getheader('Content-Security-Policy') == policy, 'Live CSP mismatch')
        return response.read()
    finally:
        conn.close()


def stage(path, data):
    """Stage beside the destination for atomic replacement."""
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as f:
        name = Path(f.name)
        try:
            f.write(data)
            f.flush()
            os.fchmod(f.fileno(), path.stat().st_mode & 0o777)
        except BaseException:
            name.unlink()
            raise
    return name


def remote_install():
    """Executed on the host under the same flock as the main site deploy."""
    import signal
    stream = sys.stdin.buffer
    path, old_page, old_config, size, expected = json.loads(stream.readline())
    page = Path('/opt/openphysics/reads' + path)
    config = Path('/etc/caddy/openphysics.caddy')
    main = Path('/etc/caddy/Caddyfile')
    before = {page: page.read_bytes(), config: config.read_bytes()}
    require([digest(before[p]) for p in before] == [old_page, old_config],
            'Remote reader or Caddy snippet changed. Aborting.')
    data = stream.read(size)
    require(digest(data) == expected, 'Incomplete transfer')
    new_page, new_config = data.split(b'\0', 1)
    previous = main.read_bytes()
    include = b'import /etc/caddy/openphysics.caddy'
    require(previous.splitlines().count(include) == 1, 'Unexpected Caddy import')
    require(previous.count(include) == 1, 'Ambiguous Caddy import')
    staged = {}
    changed = []
    reload_cmd = ['systemctl', 'reload', 'caddy']
    for sig in (signal.SIGHUP, signal.SIGTERM, signal.SIGALRM):
        signal.signal(sig, lambda *_: sys.exit('Deployment interrupted'))
    try:
        staged[page] = stage(page, new_page)
        staged[config] = stage(config, new_config)
        candidate = previous.replace(include, b'import ' + os.fsencode(staged[config]))
        staged[main] = stage(main, candidate)
        subprocess.run(['runuser', '-u', 'caddy', '--', 'caddy', 'validate',
                        '--config', staged[main], '--adapter', 'caddyfile'],
                       check=True, stdout=sys.stderr)
        require(main.read_bytes() == previous, 'Caddyfile changed during validation')
        for dest, original in before.items():
            require(dest.read_bytes() == original, 'Concurrent edit on host')
            changed.append(dest)
            staged[dest].replace(dest)
        subprocess.run(reload_cmd, check=True, stdout=sys.stderr)
        print('READY', flush=True)
        signal.alarm(90)
        require(stream.readline() == b'COMMIT\n', 'No confirmation from publisher')
        signal.alarm(0)
    except BaseException:
        signal.alarm(0)
        if changed:
            for dest in changed:
                stage(dest, before[dest]).replace(dest)
            subprocess.run(reload_cmd, check=True, stdout=sys.stderr)
            print('Restored previous reader and Caddy snippet', file=sys.stderr)
        raise
    finally:
        for tmp in staged.values():
            tmp.unlink(missing_ok=True)


def publish(host, path, page, old, new):
    require(re.fullmatch(r'[a-zA-Z0-9_][a-zA-Z0-9_.@:-]*', host), 'Invalid SSH host')
    _, policy, old_pin, _ = route(old.decode())
    previous = live(path, policy)
    require(script_pin(previous) == old_pin, 'Current page does not match the old script pin')
    require(b'\0' not in page, 'Invalid reader')
    data = page + b'\0' + new
    header = json.dumps([path, digest(previous), digest(old), len(data), digest(data)])
    source = 'import hashlib,json,os,subprocess,sys,tempfile\nfrom pathlib import Path\n'
    source += '\n'.join(inspect.getsource(f) for f in (require, digest, stage, remote_install))
    command = ('flock -x /run/lock/openphysics-deploy.lock python3 -B -c '
               + shlex.quote(source + '\nremote_install()'))
    ssh = ['ssh', '-o', 'BatchMode=yes', '-o', 'StrictHostKeyChecking=yes',
           '-o', 'UpdateHostKeys=no', '--', host, command]
    # EOF before COMMIT tells the host to restore both files while it still holds the lock.
    installed = False
    try:
        with subprocess.Popen(ssh, stdin=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
            with proc.stdin as channel:
                channel.write(header.encode() + b'\n' + data)
                channel.flush()
                require(proc.stdout.readline() == b'READY\n', 'Host did not confirm reload')
                require(live(path, route(new.decode())[1]) == page, 'Published bytes differ')
                require(CADDY.read_bytes() == old, 'Local Caddy snippet changed')
                if old != new:
                    stage(CADDY, new).replace(CADDY)
                    installed = True
                channel.write(b'COMMIT\n')
        require(proc.returncode == 0, 'SSH failed. Verify host and sibling snippet before retrying.')
    except BaseException:
        if installed and CADDY.read_bytes() == new:
            stage(CADDY, old).replace(CADDY)
        raise


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument('--apply', metavar='HOST', help='publish via SSH and update the sibling Caddy pin')
    args = parser.parse_args()
    page, lock = (ROOT / PAGE).read_bytes(), (ROOT / LOCK).read_bytes()
    require(json.loads(lock).get('page') == digest(page), 'Page SHA-256 differs from lock.json')
    config = CADDY.read_bytes().decode()
    path, policy, old_pin, (start, end) = route(config)
    pin = script_pin(page)
    block = config[start:end].replace(policy, policy.replace(old_pin, pin), 1)
    patched = config[:start] + block + config[end:]
    print(f'https://{DOMAIN}{path}\n{digest(page)}\n{old_pin} -> {pin}')
    if args.apply is None:
        print('Offline dry run. Use --apply HOST after pushing main.')
        return
    check_pushed(page, lock)
    publish(args.apply, path, page, config.encode(), patched.encode())
    print('Published and verified reader and CSP.')


if __name__ == '__main__':
    main()
