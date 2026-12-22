"""Read-only checks of the project's current research records."""
import json
from datetime import datetime
from pathlib import Path
from collections import Counter

root = Path(__file__).resolve().parents[3]
base = root / ".openphysics/research"


def read(name):
    return json.loads((base / (name + ".json")).read_text())


claims, logs, authors = read("claims"), read("contributions"), read("authors")
slack = (base / "slack.md").read_text()
issues = []
for label, records in (("claims", claims), ("contributions", logs)):
    if not records:
        issues.append(label + " empty, coverage unknown")
    for key, count in Counter(r.get("id") for r in records).items():
        if not key or count > 1:
            issues.append(f"{label} missing or duplicate ID {key}")
ids = {r.get("id") for r in claims}
for row in claims + logs:
    key = row.get("id")
    for person in row.get("authors", []) + row.get("credit", []):
        if person not in authors:
            issues.append(f"{key} unknown author {person}")
    for ref in row.get("claims", []) + row.get("inputs", []):
        if ref not in ids:
            issues.append(f"{key} unresolved claim {ref}")
for row in logs:
    stamp = row.get("at")
    try:
        if not isinstance(stamp, str) or "T" not in stamp.upper() or datetime.fromisoformat(stamp.upper().replace("Z", "+00:00")).tzinfo is None:
            raise ValueError
    except ValueError:
        issues.append(f"{row['id']} missing or invalid at timestamp")
    for name in row.get("files", []):
        path = (root / name).resolve()
        if root in path.parents:
            relative = path.relative_to(root)
            if relative.parts[0] == "scratch":
                continue
            if not path.exists() and (root / "scratch" / relative).is_file():
                continue  # Historical citation to a retired source.
        if root not in path.parents or not path.is_file():
            issues.append(f"{row['id']} check file {name}")
    for link in row.get("sources", []):
        if ".slack.com/archives/" in link and link not in slack:
            issues.append(f"{row['id']} check whether source was attachment-only")
print(f"{len(logs)} contributions, {len(claims)} claims, {len(issues)} review items")
for issue in issues:
    print(issue)
raise SystemExit(1 if issues else 0)
