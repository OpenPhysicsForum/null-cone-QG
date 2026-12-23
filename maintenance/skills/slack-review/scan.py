"""Collect authorized Slack messages for local review, then record completed coverage."""
import hashlib, argparse, datetime as dt, json, os, re, tempfile, urllib.parse, urllib.request
from pathlib import Path

UTC=dt.timezone.utc
def require(value,message):
    if not value:
        raise ValueError(message)

def seconds(s):
    return dt.datetime.fromisoformat(s.replace('Z','+00:00')).timestamp()

def collect(page,channel,start,end):
    def pages(method,**params):
        cursor=''
        while True:
            response=page(method,channel=channel,limit=100,cursor=cursor,**params)
            require(response.get('ok'), 'Slack request failed')
            yield from response['messages']
            cursor=response.get('response_metadata',{}).get('next_cursor','')
            require(cursor or not response.get('has_more'), 'Incomplete Slack pagination')
            if not cursor:
                break
    messages={}
    def consider(m):
        key=m['ts']
        changed=max(float(key),float(m.get('edited',{}).get('ts',key)))
        if start <= changed < end and (m.get('text','').strip() or m.get('files')):
            messages[key]=dict(ts=key,author=m.get('user'),text=m.get('text',''),
                files=[f.get('name') for f in m.get('files',[])],thread=m.get('thread_ts'),
                permalink='https://openphysics.slack.com/archives/'+channel+'/p'+key.replace('.',''),
                source_id='slack-'+hashlib.sha256((channel+':'+key).encode()).hexdigest()[:24],
                decision=None)
    # Older roots and replies can be edited after the previous check.
    for root in pages('history',latest=str(end)):
        consider(root)
        if root.get('reply_count'):
            for m in pages('replies',ts=root['ts'],latest=str(end)):
                consider(m)
    return [messages[k] for k in sorted(messages)]

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self,*args):
        return None

def request(method,**params):
    url='https://slack.com/api/conversations.'+method+'?'+urllib.parse.urlencode(params)
    req=urllib.request.Request(url,headers={'Authorization':'Bearer '+os.environ['SLACK_TOKEN']})
    with urllib.request.build_opener(NoRedirect).open(req,timeout=25) as stream:
        return json.load(stream)

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('action',choices=['scan','finish'])
    parser.add_argument('packet',type=Path)
    args=parser.parse_args()
    state_path=Path('maintenance/slack.json')
    state=json.loads(state_path.read_text())
    channel=state['channel'] or os.environ.get('SLACK_CHANNEL','')
    require(re.fullmatch('C[A-Z0-9]+',channel), 'Check project channel')
    if args.action=='scan':
        require(Path.cwd().resolve() not in args.packet.resolve().parents,'Keep review packets outside the checkout')
        end=dt.datetime.now(UTC)
        start=seconds(state['last_checked']) if state['last_checked'] else 0
        rows=collect(request,channel,start,end.timestamp())
        packet=dict(channel=channel,previous=state,through=end.isoformat(),count=len(rows),messages=rows)
        with args.packet.open('x',opener=lambda p,flags: os.open(p,flags,0o600)) as f:
            json.dump(packet,f,indent=2,ensure_ascii=False)
        print(len(rows),'messages for review. Cursor unchanged.')
        return
    packet=json.loads(args.packet.read_text())
    require(packet['channel']==channel,'Wrong project channel')
    require(packet['previous']==state,'Another reviewer advanced the cursor')
    require((seconds(state['last_checked']) if state['last_checked'] else 0)<seconds(packet['through'])<=dt.datetime.now(UTC).timestamp(),'Invalid interval')
    notes=Path('.openphysics/research/slack.md').read_text()
    rows=packet['messages']
    require(len({m['ts'] for m in rows})==len(rows)==packet['count'],'Incomplete packet')
    for m in rows:
        decision=m['decision']
        require(decision in ['physics','reference','both','skip','file','duplicate'],'Unreviewed message '+m['ts'])
        if decision in ['physics','reference','both','duplicate']:
            link='https://openphysics.slack.com/archives/'+channel+'/p'+m['ts'].replace('.','')
            source='slack-'+hashlib.sha256((channel+':'+m['ts']).encode()).hexdigest()[:24]
            require(source in notes and link not in notes,'Check public source ID in slack.md: '+m['ts'])
    lock=state_path.with_suffix('.lock')
    with lock.open('x'):
        try:
            require(json.loads(state_path.read_text())==state,'Stale review')
            state.update(last_checked=packet['through'],reviewed=len(rows))
            with tempfile.NamedTemporaryFile('w',dir=state_path.parent,delete=False) as f:
                json.dump(state,f,indent=2)
                f.write('\n')
            os.replace(f.name,state_path)
        finally:
            lock.unlink()
    print('Checked through',state['last_checked'])

if __name__=='__main__':
    main()
