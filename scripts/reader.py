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
REFERENCES = "docs/references/"
RESTORE = "scripts/restore_references.py"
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


def relevant(name):
    if name.startswith(REFERENCES) or name == RESTORE:
        return True
    if name in (PAGE, LOCK, "README.md", "comparator.md", "docs/reader/README.md"):
        return False
    return (name.endswith((".tex", ".lean", ".pdf", ".md", ".sty")) or
            name in ("lean-toolchain", "lake-manifest.json", "scripts/reader.py",
                     "scripts/audit_reader.py", "docs/reader/evidence.js") or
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


def reference_records(actual, tree=None):
    """Bind the published reading to its inventory without fetching optional papers."""
    name = REFERENCES + "manifest.json"
    require(name in actual and RESTORE in actual, "Missing reference inventory or restore script")
    manifest = json.loads(read(name, tree))
    hashes = manifest["sha256"]
    optional = set(manifest["optional"])
    require(manifest["version"] == 1 and optional <= hashes.keys(), "Invalid reference inventory")
    require(all(p.startswith(("cited/", "primary/", "follow-ups/")) and
                p.endswith((".pdf", ".tex", ".tar.gz")) and ".." not in p.split("/")
                for p in optional), "Only source files may be optional")
    published = {REFERENCES + p: h for p, h in hashes.items() if p not in optional}
    found = {p: h for p, h in actual.items()
             if p.startswith(REFERENCES) and p not in (name, REFERENCES + ".gitignore")}
    different = sorted(p for p in found.keys() | published.keys() if found.get(p) != published.get(p))
    require(not different, "Reference manifest differs from Git.\n" + "\n".join(different))
    return set(found) | {name, REFERENCES + ".gitignore", RESTORE}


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
    reference_records(actual, tree)
    page=read(PAGE,tree)
    require(lock["page"]==digest(page), "Reader HTML differs from its release")
    data=extract(page)
    manifest=json.loads(read(RELEASES,tree))
    by_id={c["id"]:c["credit"] for c in json.loads(read(".openphysics/research/claims.json",tree))}
    by_event={r["id"]:r["authors"] for r in json.loads(read(".openphysics/research/contributions.json",tree))}
    credits={event["id"]:event["credit"] for event in manifest["updates"]}
    credits["clock-window"]="local:sabrina-pasterski"
    for state in data["states"]:
        if state["key"] in credits:
            credit=credits[state["key"]]
            authors=by_event.get(state["key"],[credit])
            byline=", ".join(data["aliases"][a] for a in authors)
            require(all(row["author"]==byline for row in state["rows"]),
                    "Incorrect contribution byline for "+state["key"])
            require(all(row["credit"]==by_id.get(key,[credit]) for key,rows in data["records"].items()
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


AUDIT_BASE = None

def audit(folder):
    if AUDIT_BASE:
        # A documentation-only release can reuse the locked evidence for
        # identical source, toolchain, dependency and checker inputs.
        expected=json.loads(read(LOCK,AUDIT_BASE))["inputs"]
        current=inventory()
        def relevant(k):
            return (k.endswith((".lean","lean-blocks.json")) or
                    k in ("lean-toolchain","lake-manifest.json","scripts/audit_reader.py"))
        subset={k:v for k,v in expected.items() if relevant(k)}
        require(subset and subset=={k:v for k,v in current.items() if relevant(k)},
                "Lean inputs changed. Run a fresh audit.")
        for k in subset:
            require(digest(read(k,AUDIT_BASE))==subset[k], "Stale audit base: "+k)
        print("Reusing unchanged Lean evidence from",AUDIT_BASE,folder.name)
        return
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
    by_id={c["id"]:c["credit"] for c in load(ROOT/".openphysics/research/claims.json")}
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
                    section=previous[-1]["section"] if previous else event["section"],credit=by_id.get(key,[event["credit"]]))
        require("page" in c or "anchor" in c or "decl" in c, "Missing source for "+key)
        if "page" in c or "anchor" in c:
            anchor="page="+str(c["page"]) if "page" in c else c["anchor"]
            if "anchor" in c:
                headings = re.findall(r"^## (.+)$", (folder/event["note"]).read_text(), re.M)
                require(any(h == anchor.upper() or re.sub(r"[^a-z0-9 -]", "", h.lower()).replace(" ", "-") == anchor for h in headings), "Missing note heading "+anchor)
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
    for path in initial.keys()-frozen.keys()-reference_records(initial):
        require(path.startswith(roots) or path in {RELEASES,".openphysics/research/README.md","scripts/reader.py","scripts/audit_reader.py","docs/reader/evidence.js"},
                "Register a reader update for "+path)
    audit(ROOT/"docs/diamond")
    with tempfile.TemporaryDirectory() as td:
        page=Path(td)/"paper.html"
        page.write_bytes(read(PAGE,V5))
        s=project(page)
    install(s,ROOT/"docs/diamond",CLOCK,"2026-12-21T04:18:28Z")
    s["aliases"].update(load(ROOT/".openphysics/research/authors.json"))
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
    out=page.encode()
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
    parser.add_argument("--reuse-audits-from")
    args=parser.parse_args()
    if args.action=="build":
        require(not args.tree,"Build from a checkout")
        if args.reuse_audits_from:
            AUDIT_BASE=args.reuse_audits_from
            require(re.fullmatch("[a-f0-9]{40}",AUDIT_BASE), "Supply a full audit base")
            git("merge-base","--is-ancestor",AUDIT_BASE,"HEAD")
        build()
    else:
        check(args.tree)
