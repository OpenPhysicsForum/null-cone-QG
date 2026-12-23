#!/usr/bin/env python3
"""Rebuild the Null Cone reader or check an exact Git tree before publication."""
import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
PAGE = "docs/claim-circuit.html"
LOCK = "docs/reader/lock.json"
RELEASES = "docs/reader/releases.json"
BASE = "cfc349a6378f629a36ea54de3f8cdc4455dc83be"
V5 = "25685955444f28fe67afebee03ca7f2b8fb35302"
CLOCK = "69c2b299a7e374c2273aa352edd4b164737db5f9"
URL = "https://github.com/OpenPhysicsForum/null-cone-QG/blob/main/"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT)


def digest(data):
    return hashlib.sha256(data).hexdigest()


"""Apply reviewed English readings after loading the original audited evidence."""
import hashlib,json
def display(page,folder):
    ids=json.loads((folder/'claim-ids.json').read_text())
    prose=json.loads((folder/'readings.json').read_text())
    start=page.index('const D=')+len('const D=')
    data,end=json.JSONDecoder().raw_decode(page,start)
    assert set(data['records'])<=ids.keys() and len(set(ids.values()))==len(ids)
    edits=[]
    for key,rows in data['records'].items():
        for i,row in enumerate(rows):
            digest=hashlib.sha256(row['claim'].encode()).hexdigest()
            if digest in prose:
                edits.append([key,i,*prose[digest]])
    dump=lambda x: json.dumps(x,ensure_ascii=False,separators=(',',':')).replace('<',r'\u003c')
    code="""
for(const [key,label] of Object.entries(%s)){D.ids[key]=label;D.codes[label]=key}
for(const [alias,key] of Object.entries(D.fold||{}))if(D.ids[key])D.ids[alias]=D.ids[key];
for(const [key,i,title,claim] of %s)Object.assign(D.records[key][i],{title,claim});
"""%(dump(ids),dump(edits))
    bundles=json.loads((folder/'bundles.json').read_text())
    code+="\nconst bundles="+dump(bundles)+";\n"+(folder/'group.js').read_text()
    pos=page.index('\n',end)+1
    return page[:pos]+code+page[pos:]

def relevant(name):
    if name.startswith("agents/") and name.endswith(".md"):
        return False
    if name in (PAGE, LOCK, "README.md", "comparator.md", "docs/reader/README.md"):
        return False
    return (name.endswith((".tex", ".lean", ".pdf", ".md", ".sty")) or
            name in ("lean-toolchain", "lake-manifest.json", "scripts/reader.py",
                     "scripts/audit_reader.py", "docs/reader/group.js", "docs/reader/evidence.js") or
            name.startswith("docs/") and name.endswith((".json", ".txt", ".py")))


def files(tree=None):
    names = (git("ls-tree", "-rz", "--name-only", tree) if tree else
             git("ls-files", "-z", "--cached", "--others", "--exclude-standard"))
    return {s for s in names.decode().split("\0") if relevant(s) and
            (tree or (ROOT / s).is_file())}


def read(name, tree=None):
    return git("show", tree + ":" + name) if tree else (ROOT / name).read_bytes()


def inventory(tree=None):
    return {s:digest(read(s, tree)) for s in sorted(files(tree))}


def extract(page):
    return json.JSONDecoder().raw_decode(page.decode().split("\nconst D=", 1)[1])[0]


def summary(data):
    s = data["states"][-1]
    return dict(step=s["bookmark"], chips=len(s["statuses"]), links=s["links"],
                statuses=dict(Counter(s["statuses"].values())), main=data["mainOrder"])


def verify_matches(data, manifest, tree=None):
    """Reject a stale statement, missing component or new ID in a reviewed exact match."""
    for entry in manifest["updates"]:
        cards=json.loads(read("docs/"+entry["directory"]+"/cards.json",tree))
        state=next(st for st in data["states"] if st["key"]==entry["id"])
        before=data["states"][state["index"]-2]
        if cards and all("discharge" in c for c in cards.values()):
            # A proof-only update must leave the rest of the map intact.
            expected={**before["statuses"], **dict.fromkeys(cards,"solved")}
            require(state["statuses"]==expected and set(state["changed"])==set(cards),
                    "Unexpected chip or revision in proof update "+entry["id"])
        for k,c in cards.items():
            if "discharge" not in c:
                continue
            review=c["discharge"]
            require(before["statuses"].get(k)==review["previous"] and state["statuses"].get(k)=="solved"
                    and k in state["changed"] and data["ids"][k]==c["code"], "Bad status transition "+k)
            records=data["records"][k]
            active=[r for r in records if r["step"]<=before["index"]<r["until"]]
            require(any(r["claim"]==c["claim"] and r["title"]==c["title"] and not r["part"] for r in active),
                    "Existing statement differs for "+k)
            require(any(r["step"]==state["index"] and r["decl"]==c["decl"] and r["status"]=="solved"
                        and not r["part"] for r in records), "No exact checked record for "+k)
            for code,lemma in review.get("lemmas",{}).items():
                source=read(lemma["source"],tree)
                require(digest(source)==lemma["sha256"] and set(lemma["axioms"])<=ALLOWED,
                        "Stale library evidence for "+code)
                require(any(r["kind"]=="Lean" and data["ids"].get(r["original"])==code
                            and r["status"]=="solved" and r["claim"]==lemma["signature"]
                            and r["doc"]==lemma["source"] and lemma["name"].split(".")[-1] in r["claim"]
                            for r in active), "Unverified component "+code)


def check(tree=None):
    if tree:
        require(re.fullmatch("[a-f0-9]{40}", tree), "Use a full commit ID")
    lock=json.loads(read(LOCK,tree))
    actual=inventory(tree)
    stale=sorted(k for k in actual.keys()|lock["inputs"].keys() if actual.get(k)!=lock["inputs"].get(k))
    require(not stale, "Reader inputs changed. Review the cards and run scripts/reader.py build.\n"+"\n".join(stale))
    page=read(PAGE,tree)
    require(lock["page"]==digest(page), "Reader HTML differs from its release")
    data=extract(page)
    manifest=json.loads(read(RELEASES,tree))
    credits={event["id"]:event["credit"] for event in manifest["updates"]}
    credits["clock-window"]="local:sabrina-pasterski"
    for state in data["states"]:
        if state["key"] in credits:
            credit=credits[state["key"]]
            require(all(row["author"]==data["aliases"][credit] for row in state["rows"]),
                    "Incorrect contribution byline for "+state["key"])
            require(all(row["credit"]==[credit] for rows in data["records"].values()
                        for row in rows if row["step"]==state["index"]),
                    "Incorrect claim credit for "+state["key"])
    # Check the recorded statuses against the actual proof evidence in this tree.
    verify_matches(data,manifest,tree)
    for entry in manifest["updates"]:
        folder="docs/"+entry["directory"]+"/"
        for name,sha in entry["reviewed"].items():
            require(actual.get(folder+name)==sha, "Evidence differs from review for "+name)
        cards=json.loads(read(folder+"cards.json",tree))
        audit_path=folder+"lean-blocks.json"
        evidence=json.loads(read(audit_path,tree)) if audit_path in actual else {"statements":[],"files":{}}
        for name,sha in evidence["files"].items():
            require(actual.get(folder+name)==sha, "Lean evidence differs for "+name)
        keys={c["decl"]:k for k,c in cards.items() if "decl" in c}
        state=next(st for st in data["states"] if st["key"]==entry["id"])
        for key,c in cards.items():
            require(data["ids"].get(key)==c["code"] and key in state["statuses"], "Missing chip "+key)
            matches=[r for r in data["records"][key] if r["step"]==state["index"]]
            require(matches and all(r["title"]==c["title"] and r["claim"]==c["claim"] for r in matches),
                    "Stale chip text "+key)
        for stmt in evidence["statements"]:
            key=keys[stmt["decl"]]
            records=[r for r in data["records"][key] if r["decl"]==stmt["decl"] and r["step"]==state["index"]]
            require(len(records)==1 and set(stmt.get("axioms",()))<=ALLOWED, "Incomplete audit "+key)
            require(set(records[0]["inputs"])=={keys[x] for x in stmt["inputs"]}, "Stale inputs "+key)
            require(state["statuses"][key]==("solved" if "axioms" in stmt else "reported"), "Status mismatch "+key)
    require(lock["summary"]==summary(data), "Reader counts or targets differ")
    print("Reader verified", lock["summary"])


def audit(folder):
    subprocess.run([sys.executable,"-B",str(ROOT/"scripts/audit_reader.py"),
                    str(folder),"--check"],cwd=ROOT,check=True)


def load(p):
    return json.loads(p.read_text())


def add_update(s, event, reviews):
    name = event["directory"]
    require(re.fullmatch(r"[a-z0-9-]+",name), "Bad directory")
    prefix = "docs/"+name+"/"
    folder = ROOT/prefix
    sources = {p.name:digest(p.read_bytes()) for p in folder.iterdir()
               if p.suffix in {".lean", ".tex", ".pdf", ".md"} or p.name in {"blocks.json", "lean-blocks.json"}}
    require(sources == event["reviewed"], "Review the changed evidence and card matches in "+name)
    cards = load(folder/"cards.json")
    blocks = load(folder/"blocks.json")
    block_ids = {c["block"]:k for k,c in cards.items() if "block" in c}
    require(Counter(x["id"] for x in blocks)==Counter(list(block_ids)), "Unmapped or repeated note block")
    graph = {x["id"]:x["inputs"] for x in blocks}
    proof = load(folder/"lean-blocks.json") if (folder/"lean-blocks.json").exists() else {"files":{},"statements":[]}
    require(set(proof["files"])=={p.name for p in folder.glob("*.lean")}, "Unregistered Lean file")
    formal = {r["decl"]:r for r in proof["statements"]}
    keys = {c["decl"]:k for k,c in cards.items() if "decl" in c}
    require(Counter(c["decl"] for c in cards.values() if "decl" in c)==Counter(list(formal)),
            "Each audited declaration needs exactly one card")
    for block in blocks:
        if "lean" in block:
            require(cards[block_ids[block["id"]]]["decl"].split(".")[-1]==block["lean"],
                    "Wrong Lean counterpart in diagram")
    require(all(p.name in {event["note"],event["source"],"README.md"} or p.name.endswith("-graph.tex")
                for p in folder.iterdir() if p.suffix in (".tex",".pdf",".md")), "Unmapped note")
    if proof["files"]:
        audit(folder)
    require((folder/event["source"]).is_file(),"Missing source")
    require(set(event["rows"])==({"Notes","Lean"} if formal else {"Notes"}),"Missing contribution")
    for kind,(title,summary_text) in event["rows"].items():
        sources=[event["note"]] if kind=="Notes" else list(proof["files"])
        first=event["source"] if kind=="Notes" else sources[0]
        s["contributions"].append(dict(id=event["id"]+"-"+kind.lower(), event=event["id"],
            bookmark=event["bookmark"],at=event["at"],label=event["label"],author=event["author"],
            kind=kind,title=title,summary=summary_text,url=URL+prefix+first,
            files=[dict(path=prefix+f,added=len((folder/f).read_text().splitlines()),removed=0,
                        url=URL+prefix+f) for f in sources]))
    for key,c in cards.items():
        existing=key in s["labels"]
        require(s["labels"].setdefault(key,c["code"])==c["code"], "Changed label "+key)
        require(not existing or c.get("same") is True, "Review exact merge for "+key)
        merged = existing and "decl" in c
        require(merged == ("discharge" in c), "Review the scope before linking a proof to "+key)
        previous = [row for row in s["records"] if row["id"] == key] if existing else []
        if merged:
            decision=c["discharge"]
            require(c.get("same") and decision.get("scope") and decision.get("previous")=="reported"
                    and "block" in c and "anchor" in c, "Missing exact-claim review for "+key)
            require(any(row["title"]==c["title"] and row["claim"]==c["claim"] and not row.get("until")
                        for row in previous), "Changed statement on "+key)
            require("axioms" in formal[c["decl"]], "A definition cannot discharge "+key)
            reviews.append((event["id"],key,"reported","solved",decision["scope"]))
        common=dict(id=key,title=c["title"],claim=c["claim"],step=event["id"],
                    section=previous[-1]["section"] if previous else event["section"],credit=[event["credit"]])
        require("page" in c or "anchor" in c or "decl" in c, "Missing source for "+key)
        if "page" in c or "anchor" in c:
            anchor="page="+str(c["page"]) if "page" in c else c["anchor"]
            if "anchor" in c:
                require("\n## "+anchor.upper()+"\n" in (folder/event["note"]).read_text(),"Missing note heading "+anchor)
            inputs=([block_ids.get(k,k) for k in graph[c["block"]]] if "block" in c else c["inputs"])
            s["records"].append(dict(common,kind="Notes",doc=prefix+event["note"],
                inputs=inputs,status=c.get("status","reported"),file_label=name+"/"+event["note"],
                source=URL+prefix+event["source"]+"#"+anchor))
        if "decl" in c:
            r=formal[c["decl"]]
            checked="axioms" in r
            require(set(r.get("axioms",()))<=ALLOWED, "Unexpected axiom")
            require(merged or c["code"].startswith("L" if checked else "D"),"Proof kind mismatch "+key)
            s["records"].append(dict(common,kind="Lean",decl=c["decl"],doc=prefix+r["file"],
                file_label=name+"/"+r["file"],inputs=[keys[x] for x in r["inputs"]],
                status="checked" if checked else "reported",verified=checked,
                source=URL+prefix+r["file"]+f'#L{r["line"]}-L{r["end"]}'))
        if "review" in c:
            require(existing and c.get("status")=="conditional" and c["review"]=="proposed"
                    and c.get("reason") and "anchor" in c, "Only reviewed conditional implications are supported")
            reviews.append((event["id"],key,c["review"],c["status"],c["reason"]))
        for peer in c.get("related",[]):
            s["related"].append([peer,key])
        if "argument" in c:
            s["argument_order"].append(key)
            s["result_kinds"][key]=c["argument"]


def build():
    rc=Path(os.environ.get("RESEARCH_CIRCUIT",ROOT.parent/"CyclicHRT/ResearchCircuit")).resolve()
    require((rc/"projects/null_cone/diamond.py").is_file(),"Set RESEARCH_CIRCUIT to the reviewed harness checkout")
    sys.path.insert(0,str(rc))
    from projects.null_cone.adapter import project
    from projects.null_cone.diamond import install
    from research_circuit.viewer.reader import compile_reader, render
    initial=inventory()
    manifest=load(ROOT/RELEASES)
    frozen=inventory(BASE)
    for path,sha in frozen.items():
        require(initial.get(path)==sha, "Historical source changed. Record a reviewed revision first: "+path)
    roots=tuple("docs/"+e["directory"]+"/" for e in manifest["updates"])
    # Keep project records hashed in the lock without creating new proof releases.
    records = {
        ".openphysics/research/README.md", ".openphysics/research/slack.md",
        "maintenance/README.md", "scratch/README.md", "external/README.md",
        "docs/references/null-cone-v5.md",
        *(f"scratch/docs/references/null-cone-v{i}.md" for i in range(1, 5)),
        *(f"maintenance/skills/{skill}/SKILL.md" for skill in
          ("file-replacements", "claim-review", "log-audit", "openphysics-commit", "shared-files", "slack-review")),
    }
    for path in initial.keys()-frozen.keys()-records:
        require(path.startswith(roots) or path in {RELEASES,"scripts/reader.py","scripts/audit_reader.py","docs/reader/evidence.js"},
                "Register a reader update for "+path)
    audit(ROOT/"docs/diamond")
    with tempfile.TemporaryDirectory() as td:
        page=Path(td)/"paper.html"
        page.write_bytes(read(PAGE,V5))
        s=project(page)
    install(s,ROOT/"docs/diamond",CLOCK,"2026-12-21T04:18:28Z")
    s["plans"]["All"].update(manifest["plan"])
    reviews=[]
    for event in manifest["updates"]:
        add_update(s,event,reviews)
    data=compile_reader(s)
    verify_matches(data,manifest)
    prior=extract(read(PAGE,BASE))
    # The original snapshot credited the tool on both Clock windows rows.
    # Correct that byline explicitly while still checking every other field.
    for state in prior["states"]:
        if state["key"]=="clock-window":
            for row in state["rows"]:
                row["author"]=s["aliases"]["local:sabrina-pasterski"]
    states=data["states"]
    require(prior["states"]==states[:len(prior["states"])] and prior["mainOrder"]==data["mainOrder"],
            "Historical state or main result changed")
    require(len(set(z["bookmark"] for z in states))==len(states),"Duplicate timeline bookmark")
    # Reviews change the aggregate chip only from the event onward. Preserve every
    # source reading, including the original paper status and proof dependencies.
    for event,key,old,new,reason in reviews:
        start=next(z["index"] for z in states if z["key"]==event)
        require(states[start-2]["statuses"][key]==old,"Stale review for "+key)
        if new=="solved":
            # The compiler alone assigns Solved from the new audited record.
            require(states[start-1]["statuses"][key]=="solved" and key in states[start-1]["changed"],
                    "The exact proof did not update "+key)
            for state in states[start-1:]:
                state.setdefault("reviews",{})[key]=reason
            continue
        for state in states[start-1:]:
            require(state["statuses"][key]==old,"Conflicting evidence on "+key)
            state["statuses"][key]=new
            state.setdefault("reviews",{})[key]=reason
        states[start-1]["changed"]=sorted(set(states[start-1]["changed"])|{key})
    # Only edit exact historical text. Leave future revisions untouched.
    wording = {'d003': ['Version 1 pair overlap', 'The complex overlap for mode k is 2(Δqₖ)⁴ exp(−2ik/s), with the phase convention of version 1.', 'Complex overlap for a single mode', 'The complex overlap for mode k is 2(Δqₖ)⁴ exp(−2ik/s), with the phase convention of version 1.'],
               'f39': ['The finite-ℏ tail estimate remains heuristic', 'The review reports order-by-order control of the projected Gaussian overlap in ℏ. The tail estimate for the noncommuting clock operators leaves control at finite ℏ open.', 'The finite-ℏ tail estimate remains heuristic', 'The projected Gaussian overlap is controlled order by order in ℏ. The heuristic tail estimate for noncommuting clock operators leaves control at finite ℏ open.'],
               'f59': ['The wedge has the same inverse temperature', 'The review compares the inverse temperature 2π in boost rapidity with the Bisognano–Wichmann value for the quantum field theory vacuum restricted to a wedge.', 'Wedge temperature in boost rapidity', 'The inverse temperature 2π in boost rapidity agrees with the Bisognano–Wichmann value for the quantum field theory vacuum restricted to a wedge.'],
               'f82': ['The type after gluing remains to be determined', 'To compare the diamond with a subregion of a larger system, one must determine the type of its represented subalgebra after gluing. The review leaves this open.', 'Algebra type after gluing', 'What is the type of the represented diamond subalgebra after gluing it into a larger system?'],
               'f83': ['The proposed hierarchy of types', 'The review describes an expected hierarchy from type III₁ in quantum field theory through type II in perturbative gravity with an observer to type I in the nonperturbative description.', 'Proposed hierarchy of regional algebra types', 'The proposed hierarchy runs from type III₁ in quantum field theory through type II in perturbative gravity with an observer to type I in the nonperturbative description.'],
               'f85': ['A single asymptotic JT boundary', 'In the two-sided JT model coupled to matter, the review cites a type II∞ factor for one asymptotic boundary, with the other boundary in its commutant. The single-diamond construction gives type I∞ for a different algebra.', 'A single asymptotic JT boundary', 'In two-sided JT gravity coupled to matter, the algebra of one asymptotic boundary is reported to be a type II∞ factor, with the other boundary in its commutant. The single-diamond construction gives type I∞ for a different algebra.'],
               'f86': ['A two-sided JT test', 'The review proposes computing the algebra of one side on the glued two-sided JT Hilbert space to compare the two choices of regional algebra.', 'Regional algebras in two-sided JT gravity', 'Do the two choices of regional algebra agree on one side of the glued two-sided JT Hilbert space?'],
               'f90': ['Could log clock time transform by translation?', 'Since a corner boost rescales the affine parameter, the review suggests that the logarithm of the clock reading may transform covariantly under boosts and that projecting to the allowed window may break this covariance. Both assertions are unchecked.', 'Could log clock time transform by translation?', 'A corner boost rescales the affine parameter. Does the logarithm of the clock reading transform covariantly under this boost, and does projection to the allowed window break that covariance?'],
               'n17': ['Finite model for generator focusing', 'The reviewer interprets ∑ₖ pₖΞₖ, with nonnegative weights summing to one and Hermitian matrices Ξₖ, as a finite model for the focusing operator sampled along a single generator.', 'Finite model for generator focusing', 'The weighted sum ∑ₖ pₖΞₖ, with nonnegative weights summing to one and Hermitian matrices Ξₖ, can model the focusing operator sampled along one generator.'],
               'n28': ['Version 3 pair norm and normalization', 'Identifying the individual overlap moduli with cₖ² gives ‖ψ₂,ₙ‖² ≤ π²/(12s²) for positive s. The notes use one quarter of the normalization in (4.39). This comparison uses the sum of moduli.', 'Pair norm bound from overlap moduli', 'Identifying the individual overlap moduli with cₖ² gives ‖ψ₂,ₙ‖² ≤ π²/(12s²) for positive s. This bound uses one quarter of the normalization in (4.39). This comparison uses the sum of moduli.'],
               'n31': ['Why the signs of the cubic terms differ', 'The reviewer attributes the opposite sign in (4.40) to the change from a version 1 overlap to a version 3 commutator.', 'Cubic sign in the overlap and commutator', 'The switch from an overlap to a commutator may explain the opposite signs of the cubic terms in (4.40).'],
               'n36': ['One-generator clock integral', 'The reviewer interprets the finite matrix sum ∑ₖ Δₖ exp(Ξₖ) as a Riemann sum for the inner integral along one generator in (5.4). It omits the corner density factors.', 'One-generator clock integral', 'The finite matrix sum ∑ₖ Δₖ exp(Ξₖ) can approximate the inner integral along a single generator in (5.4) as a Riemann sum. It omits the corner density factors.'],
               'n63': ['Two decompositions of the same coefficient', 'Version 3 obtains 257/90 as 167/90 + 1. The Lean calculation arrives at the same number as 106/45 + 1/2.', 'Equivalent decompositions of the coefficient 257/90', 'The two decompositions agree exactly, 167/90 + 1 = 106/45 + 1/2 = 257/90.'],
               'n72': ['Unresolved origin of the exchange condition', 'The reviewer could not identify which amplitude axiom of Appendix E implies the exchange inequality used by the Lean argument.', 'Amplitude axioms and the exchange inequality', 'Which amplitude axiom in Appendix E, if any, implies the exchange inequality required by the Lean argument?'],
               'n74': ['Missing Fock-space clock construction', 'The source does not construct the unbounded clock operator on the incoming Fock space or its spectral projection onto a bounded clock interval.', 'Clock operator on incoming Fock space', 'How can the unbounded clock operator on the incoming Fock space and its spectral projection onto a bounded clock interval be constructed?']}
    for key,(title,statement,new_title,new_statement) in wording.items():
        for row in data["records"].get(key,[]):
            if (row["title"],row["claim"])==(title,statement):
                row.update(title=new_title,claim=new_statement)
    page=render(data)
    git_pattern="([a-f0-9]{40})"
    require(page.count(git_pattern)==1,"Changed source label format")
    page=page.replace(git_pattern, "([a-f0-9]{40}|main)")
    # Keep grouped evidence in the existing source line. Local readers open the
    # companion files beside the page. Hosted readers use the repo URLs.
    marker="  box.append(meta,el('br'))"
    require(page.count(marker)==1,"Changed reader source layout")
    page=page.replace(marker, (ROOT/"docs/reader/evidence.js").read_text()+"\n"+marker)
    entry="const ncEvents=D.states"
    require(page.count(entry)==1,"Changed reader entry point")
    page=page.replace(entry,"""if(location.protocol==='file:'){
 const prefix='https://github.com/OpenPhysicsForum/null-cone-QG/blob/main/docs/';
 document.addEventListener('click',ev=>{
  const link=ev.target.closest?.('a');
  if(!link?.href.startsWith(prefix))return;
  const path=link.href.slice(prefix.length);
  if(!/^[a-z0-9-]+\\/[A-Za-z0-9_-]+[.](?:pdf|lean|md|tex)(?:#[-a-zA-Z0-9=]+)?$/.test(path))return;
  ev.preventDefault();window.open('./'+path,'_blank','noopener,noreferrer')
 },true)
}
"""+entry)
    out=display(page,ROOT/"docs/reader").encode()
    require(initial==inventory(),"Reader inputs changed while building")
    lock=dict(inputs=initial,page=digest(out),summary=summary(data))
    for path,blob in ((PAGE,out),(LOCK,(json.dumps(lock,indent=2,ensure_ascii=False)+"\n").encode())):
        p=ROOT/path
        with tempfile.NamedTemporaryFile(dir=p.parent,delete=False) as tmp:
            tmp.write(blob)
        os.chmod(tmp.name,0o644)
        Path(tmp.name).replace(p)
    check()


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action",choices=["check","build"])
    parser.add_argument("--tree")
    args=parser.parse_args()
    if args.action=="build":
        require(not args.tree,"Build from a checkout")
        build()
    else:
        check(args.tree)
