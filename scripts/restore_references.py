#!/usr/bin/env python3
"""Restore the pinned Null Cone paper files or verify a complete offline copy."""
import argparse
from contextlib import contextmanager
import hashlib
from http.client import HTTPException
import io
import json
import os
from pathlib import Path
import re
import secrets
import stat
import sys
import tarfile
import time
from urllib.parse import urlsplit
from urllib.request import HTTPRedirectHandler, Request, build_opener

ROOT = Path(__file__).resolve().parents[1] / "docs" / "references"
LIMIT = 64 * 1024 * 1024
HOSTS = {"arxiv.org", "www.numerik.math.tugraz.at", "www.isibang.ac.in"}


def require(condition, error):
    if not condition:
        raise ValueError(error)


@contextmanager
def parent(root, name, create=False):
    """Open each directory without following symlinks, keeping the final one pinned."""
    parts = name.split("/")
    require(all(re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9._-]*", p) for p in parts),
            f"Invalid reference path {name!r}")
    flags = os.O_DIRECTORY | os.O_NOFOLLOW | os.O_RDONLY
    fd = os.open(root.parent if root == ROOT else root, flags)
    try:
        for part in ([root.name] if root == ROOT else []) + parts[:-1]:
            if create:
                try:
                    os.mkdir(part, dir_fd=fd)
                except FileExistsError:
                    pass
            child = os.open(part, flags, dir_fd=fd)
            os.close(fd)
            fd = child
        yield fd, parts[-1]
    finally:
        os.close(fd)


def verified(data, name, digest):
    require(len(data) <= LIMIT, f"File too large: {name}")
    require(hashlib.sha256(data).hexdigest() == digest, f"SHA-256 mismatch: {name}")
    return data


def read(root, name, digest=None):
    with parent(root, name) as (fd, leaf):
        flags = os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK
        with os.fdopen(os.open(leaf, flags, dir_fd=fd), "rb") as f:
            require(stat.S_ISREG(os.fstat(f.fileno()).st_mode), f"Not a file: {name}")
            data = f.read(LIMIT + 1)
    return verified(data, name, digest) if digest is not None else data


def install(name, data):
    # Link a complete, verified file into place only if the destination is absent.
    with parent(ROOT, name, create=True) as (fd, leaf):
        tmp = ".restore-" + secrets.token_hex(12)
        out = os.open(tmp, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o644, dir_fd=fd)
        try:
            with os.fdopen(out, "wb") as f:
                f.write(data)
            os.link(tmp, leaf, src_dir_fd=fd, dst_dir_fd=fd, follow_symlinks=False)
        finally:
            os.unlink(tmp, dir_fd=fd)


def tex(archive, entry):
    # Never unpack the archive onto disk or resolve member links.
    with tarfile.open(fileobj=io.BytesIO(archive), mode="r:gz") as tar:
        members = [m for m in tar if m.name == entry]
        require(len(members) == 1 and members[0].isfile() and members[0].size <= LIMIT,
                f"Expected one regular TeX member {entry!r}")
        with tar.extractfile(members[0]) as stream:
            return stream.read(LIMIT + 1)


def check_url(url):
    u = urlsplit(url)
    require(u.scheme == "https" and u.netloc in HOSTS, f"Unexpected download URL {url}")


class Redirects(HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        check_url(newurl)
        time.sleep(3)
        return super().redirect_request(req, fp, code, msg, headers, newurl)


class Downloads:
    def __init__(self):
        self.opener = build_opener(Redirects())
        self.next_call = 0

    def get(self, name, urls, digest):
        errors = []
        for url in dict.fromkeys(urls):
            check_url(url)
            time.sleep(max(0, self.next_call - time.monotonic()))
            try:
                request = Request(url, headers={"User-Agent": "OpenPhysicsForum/null-cone-QG"})
                with self.opener.open(request, timeout=60) as response:
                    return verified(response.read(LIMIT + 1), name, digest)
            except (OSError, HTTPException, ValueError) as exc:
                errors.append(f"{url} ({exc})")
            finally:
                self.next_call = time.monotonic() + 3
        raise ValueError("Download failed for " + name + ": " + ", ".join(errors))


def sources(hashes):
    papers = json.loads(read(ROOT, "papers.json", hashes["papers.json"]))
    index = json.loads(read(ROOT, "cited/index.json", hashes["cited/index.json"]))
    urls, entries = {}, {}
    for version, paper in papers.items():
        urls[paper["path"]] = [f"https://arxiv.org/pdf/{version}"]
        urls[paper["source_path"]] = [f"https://arxiv.org/src/{version}"]
        entries[paper["tex_path"]] = (paper["source_path"], paper["tex_entry"])
    for item in index:
        if item.get("file"):
            path = item["file"].removeprefix("docs/references/")
            version = item.get("version")
            pinned = [f"https://arxiv.org/pdf/{version}"] if version else []
            urls[path] = pinned + [item["retrievedFrom"]]
    return urls, entries


def missing_files(hashes):
    missing = set()
    for name, digest in hashes.items():
        require(re.fullmatch("[0-9a-f]{64}", digest), f"Bad checksum for {name}")
        try:
            read(ROOT, name, digest)
        except FileNotFoundError:
            missing.add(name)
    return missing


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--check", action="store_true", help="Verify all files offline without writing")
    mode.add_argument("--from-dir", type=Path, metavar="DIR",
                      help="Copy from an existing docs/references directory without networking")
    args = parser.parse_args()
    manifest = json.loads(read(ROOT, "manifest.json"))
    hashes, optional = manifest["sha256"], manifest["optional"]
    require(manifest["version"] == 1 and isinstance(hashes, dict) and hashes
            and isinstance(optional, list) and len(optional) == len(set(optional))
            and set(optional) <= hashes.keys(), "Invalid reference manifest")
    missing = missing_files(hashes)
    required = missing if args.check else missing.difference(optional)
    require(not required, "Missing files:\n" + "\n".join(sorted(required)))
    if missing:
        urls, entries = sources(hashes)
        require(set(optional) <= (urls.keys() | entries.keys()), "Unrecognized optional source")
        downloads = None if args.from_dir else Downloads()
        # Restore verified archives before their TeX members. Keep successful work on failure.
        order = sorted(missing, key=lambda n: (n in entries, n.startswith("cited/"), n))
        failed = []
        for i, name in enumerate(order, 1):
            print(f"[{i}/{len(order)}] {name}", flush=True)
            try:
                if name in entries:
                    archive, entry = entries[name]
                    data = tex(read(ROOT, archive, hashes[archive]), entry)
                elif args.from_dir:
                    data = read(args.from_dir, name, hashes[name])
                else:
                    data = downloads.get(name, urls[name], hashes[name])
                install(name, verified(data, name, hashes[name]))
            except (OSError, ValueError, tarfile.TarError, EOFError) as exc:
                failed.append(name)
                print(f"{name}: {exc}", file=sys.stderr)
        require(not failed, f"{len(failed)} files failed. Rerun to resume.")
        require(not missing_files(hashes), "Files disappeared during restoration")
    print(f"Verified {len(hashes)} files, including {len(optional)} optional source files.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, TypeError) as error:
        sys.exit(f"Reference verification failed: {error}")
