"""Extract Lean's local source references and check every proof with the pinned compiler."""
from pathlib import Path
import hashlib,json,os,re,subprocess,tempfile
from graphlib import TopologicalSorter
root=Path(__file__).resolve().parent
lean=os.environ.get('LEAN','lean')
def run(*args,cwd=root):
    return subprocess.check_output([lean,*args],text=True,cwd=cwd)
version=run('--version').split('version ')[1].split()[0].rstrip(',')
if version!='4.36.0': raise SystemExit('Use Lean 4.36.0')
allowed={'Quot.sound','propext','Classical.choice'}
rows=[]
def audit(stem,out):
    path=root/(stem+'.lean')
    text=path.read_text()
    src=text.splitlines()
    assert not re.search(r'\b(?:sorry|admit|axiom|unsafe)\b',text)
    run('-DwarningAsError=true','-i',str(out/(stem+'.ilean')),path.name)
    data=json.loads((out/(stem+'.ilean')).read_text())
    defs=data['decls']
    names=sorted(defs,key=lambda k:defs[k][4])
    assert len(names)==len(re.findall(r'^(?:private )?(?:theorem|structure|def) ',text,re.M))
    def full(n):
        return re.sub(r'^_private\.[^.]+\.0\.','',n)
    proof=[n for n in names if 'theorem ' in src[defs[n][4]]]
    # Append checks within the module namespace, so private helpers are checked too.
    ns=re.search('^namespace (.*)$',text,re.M)[1]
    test=text.rsplit('end '+ns,1)[0].split('#print axioms')[0]
    test+='\n'.join('#print axioms '+full(n).removeprefix(ns+'.') for n in proof)+'\nend '+ns+'\n'
    (out/path.name).write_text(test)
    log=run('-DwarningAsError=true',path.name,cwd=out)
    results=re.findall(r"'[^']+' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",log)
    assert len(results)==len(proof),(proof,log)
    checks={n:sorted(x.strip() for x in raw.split(',') if x.strip()) for n,raw in zip(proof,results)}
    deps={n:set() for n in names}
    for key,r in data['references'].items():
        ref=json.loads(key).get('c',{})
        if ref.get('m')!=stem:continue
        target=ref['n']
        # Projections and constructors belong to their structure.
        while target not in defs and '.' in target:target=target.rsplit('.',1)[0]
        if target not in defs:continue
        for usage in r['usages']:
            owner=usage[-1]
            if owner in deps and owner!=target:deps[owner].add(target)
    TopologicalSorter(deps).prepare()
    for name in names:
        a,_,b,_,line,*_=defs[name]
        row=dict(file=path.name,decl=full(name),line=line+1,end=b+1,
                 inputs=sorted(full(k) for k in deps[name]))
        if name in checks:
            row['axioms']=checks[name]
            assert set(checks[name])<=allowed
        rows.append(row)
    return hashlib.sha256(path.read_bytes()).hexdigest()
with tempfile.TemporaryDirectory() as folder:
    hashes={s+'.lean':audit(s,Path(folder)) for s in ('Window','Area','Factor')}
report=dict(version=version,files=hashes,statements=rows)
(root/'lean-blocks.json').write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n')
print(len(rows),'declarations,',sum('axioms' in r for r in rows),'checked proofs')
