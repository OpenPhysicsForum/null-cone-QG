#!/usr/bin/env python3
"""Run the release checks. --publish HOST also commits the generated pair, pushes and deploys."""
import argparse
import os
from pathlib import Path
import subprocess
import sys

import reader

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--publish", metavar="SSH_HOST")
args = parser.parse_args()
root = reader.ROOT
artifacts = [reader.PAGE, reader.LOCK]
rc = Path(os.environ.get("RESEARCH_CIRCUIT", root.parent / "CyclicHRT/ResearchCircuit")).resolve()


def run(*cmd):
    subprocess.run(cmd, cwd=root, check=True)


def clean_sources():
    extra = reader.git("status", "--porcelain", "--untracked-files=all", "--", ".",
                       *[":(exclude)" + path for path in artifacts])
    reader.require(not extra, "Commit the reviewed sources, cards and scripts locally first.\n" + extra.decode())
    reader.require(reader.git("branch", "--show-current").strip() == b"main", "Expected local main")
    reader.require(reader.git("remote", "get-url", "--push", "origin").decode().strip().removesuffix(".git")
                   in {"https://github.com/OpenPhysicsForum/null-cone-QG",
                       "git@github.com:OpenPhysicsForum/null-cone-QG"}, "Unexpected push remote")


if args.publish:
    clean_sources()
reader.build()
run("node", str(rc/"tests/review_reader.cjs"), reader.PAGE)
publish = [sys.executable, "-B", "scripts/publish_reader.py"]
if not args.publish:
    print("Local preview checked. No commit, push or deployment.")
else:
    clean_sources()
    run(*publish)
    run("git", "add", "--", *artifacts)
    if reader.git("diff", "--cached", "--name-only", "--", *artifacts):
        run("git", "commit", "-m", "Refresh claim chips and the reader from reviewed proof blocks",
            "--", *artifacts)
    commit = reader.git("rev-parse", "HEAD").decode().strip()
    reader.check(commit)
    run("git", "push", "origin", commit + ":refs/heads/main")
    run(*publish, "--apply", args.publish)
