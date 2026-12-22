"""Manual maintenance queue. Only edits tracked project files."""
import argparse
import json
from datetime import datetime, timezone
from pathlib import Path
from tempfile import NamedTemporaryFile

ROOT = Path(__file__).resolve().parent
TASKS = {p.stem: p for p in (ROOT / "tasks").glob("*.json")}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="action", required=True)
    commands.add_parser("list")
    for action in ("claim", "finish", "release"):
        cmd = commands.add_parser(action)
        cmd.add_argument("task", choices=sorted(TASKS))
        cmd.add_argument("owner")
        if action != "release":
            cmd.add_argument("scope" if action == "claim" else "outcome")
    args = parser.parse_args()
    if args.action == "list":
        for name, path in sorted(TASKS.items()):
            state = json.loads(path.read_text())
            print(name, state["active"] or "available", "last", state["last"] or "none")
        return
    path = TASKS[args.task]
    if not args.owner.strip() or not getattr(args, "scope", "x").strip() or not getattr(args, "outcome", "x").strip():
        parser.error("Provide an owner and nonempty task details")
    lock = path.with_suffix(".lock")
    try:
        lock.touch(exist_ok=False)
    except FileExistsError:
        parser.error("Task locked in this checkout. Check for another local operation.")
    try:
        state = json.loads(path.read_text())
        current = state["active"]
        now = datetime.now(timezone.utc).isoformat(timespec="seconds")
        if args.action == "claim":
            if current:
                parser.error("Already claimed by " + current["owner"])
            state["active"] = dict(owner=args.owner, scope=args.scope, started=now)
        else:
            if not current or current["owner"] != args.owner:
                parser.error("No matching claim for this owner")
            if args.action == "finish":
                state["last"] = dict(current, finished=now, outcome=args.outcome)
            state["active"] = None
        with NamedTemporaryFile("w", dir=path.parent, delete=False) as tmp:
            tmp.write(json.dumps(state, indent=2) + "\n")
        Path(tmp.name).replace(path)
        print("Local change:", path)
    finally:
        lock.unlink()


if __name__ == "__main__":
    main()
