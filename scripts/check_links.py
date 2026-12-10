#!/usr/bin/env python3
"""Check (and optionally fix) line-number links between the notes and the Lean files.

Three kinds of reference are checked, in the Markdown and LaTeX files in
``docs/``. Markdown links are relative to the file that contains them; the file
paths in LaTeX citations are relative to the repository root:

1. Markdown links to a Lean declaration, ``[`name`](File.lean#L24)``: line 24 of
   File.lean must be the keyword line (``def``, ``lemma``, ``theorem``, ...) of
   the declaration ``name``. A link title, ``[text](File.lean#L24 "name")``,
   names the declaration when the link text is something else.
2. Markdown links to a LaTeX label, ``[(2.4c)](notes.tex#L89 "eq:jt-clock")``:
   line 89 of notes.tex must contain ``\\label{eq:jt-clock}``. The title is
   required for links into .tex files.
3. LaTeX citations ``\\lean{File.lean:24} (\\lean{name})``: as in 1.

Usage:
    python3 scripts/check_links.py          # report, exit 1 on any problem
    python3 scripts/check_links.py --fix    # rewrite wrong line numbers

With --fix, a wrong line number is replaced by the line where the
declaration or label actually is. Names that cannot be found, or that occur
more than once, are reported and left alone.
"""

from __future__ import annotations

import argparse
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

MD_LINK = re.compile(
    r'\[(?P<text>[^\]]+)\]\((?P<file>[^)\s#]+)#L(?P<line>\d+)'
    r'(?:\s+"(?P<title>[^"]+)")?\)'
)
TEX_CITE = re.compile(
    r'\\lean\{(?P<file>[A-Za-z0-9_/]+\.lean):(?P<line>\d+)\}'
    r'(?P<gap>\s*)\(\\lean\{(?P<name>[^}]+)\}\)'
)
DECL_KEYWORDS = (
    'theorem', 'lemma', 'def', 'abbrev', 'structure', 'class', 'inductive',
    'instance', 'opaque', 'axiom',
)
DECL = re.compile(
    r'^\s*(?:@\[[^\]]*\]\s*)?'
    r'(?:(?:private|protected|noncomputable|nonrec|partial|unsafe|public)\s+)*'
    r'(?:' + '|'.join(DECL_KEYWORDS) + r')\s+(?P<name>[^\s:({\[]+)'
)

_cache: dict[Path, list[str]] = {}


def lines_of(path: Path) -> list[str]:
    if path not in _cache:
        _cache[path] = path.read_text(encoding='utf-8').splitlines()
    return _cache[path]


def decl_name(line: str) -> str | None:
    m = DECL.match(line)
    if not m:
        return None
    name = m.group('name')
    return name[len('_root_.'):] if name.startswith('_root_.') else name


def is_decl(line: str, name: str) -> bool:
    return decl_name(line) == name


def is_label(line: str, label: str) -> bool:
    return ('\\label{' + label + '}') in line


def find(path: Path, pred, key: str) -> list[int]:
    return [i + 1 for i, l in enumerate(lines_of(path)) if pred(l, key)]


class Report:
    def __init__(self) -> None:
        self.problems = 0
        self.fixed = 0

    def say(self, where: str, msg: str) -> None:
        print(f'{where}: {msg}')


def resolve(target: Path, line: int, pred, key: str, where: str,
            rep: Report) -> int | None:
    """Return the correct line, or None if the reference is fine."""
    if not target.is_file():
        rep.problems += 1
        rep.say(where, f'file not found: {target.relative_to(ROOT)}')
        return None
    ls = lines_of(target)
    if 1 <= line <= len(ls) and pred(ls[line - 1], key):
        return None
    hits = find(target, pred, key)
    rep.problems += 1
    rel = target.relative_to(ROOT)
    if len(hits) == 1:
        rep.say(where, f'{key}: {rel} line {line} should be {hits[0]}')
        return hits[0]
    if not hits:
        rep.say(where, f'{key}: not found in {rel}')
    else:
        rep.say(where, f'{key}: ambiguous in {rel}, lines {hits}')
    return None


def check_md(path: Path, fix: bool, rep: Report) -> str:
    text = path.read_text(encoding='utf-8')
    out, pos = [], 0
    for m in MD_LINK.finditer(text):
        target = (path.parent / m.group('file')).resolve()
        line = int(m.group('line'))
        lineno = text.count('\n', 0, m.start()) + 1
        where = f'{path.relative_to(ROOT)}:{lineno}'
        if target.suffix == '.lean':
            key = m.group('title') or m.group('text').strip('` ')
            new = resolve(target, line, is_decl, key, where, rep)
        elif target.suffix == '.tex':
            key = m.group('title')
            if not key:
                rep.problems += 1
                rep.say(where, 'link into a .tex file needs a label as title')
                continue
            new = resolve(target, line, is_label, key, where, rep)
        else:
            continue
        if fix and new is not None:
            s, e = m.span('line')
            out.append(text[pos:s] + str(new))
            pos = e
            rep.fixed += 1
    out.append(text[pos:])
    return ''.join(out)


def check_tex(path: Path, fix: bool, rep: Report) -> str:
    text = path.read_text(encoding='utf-8')
    out, pos = [], 0
    for m in TEX_CITE.finditer(text):
        target = ROOT / m.group('file')
        lineno = text.count('\n', 0, m.start()) + 1
        where = f'{path.relative_to(ROOT)}:{lineno}'
        new = resolve(target, int(m.group('line')), is_decl, m.group('name'),
                      where, rep)
        if fix and new is not None:
            s, e = m.span('line')
            out.append(text[pos:s] + str(new))
            pos = e
            rep.fixed += 1
    out.append(text[pos:])
    return ''.join(out)


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--fix', action='store_true',
                    help='rewrite wrong line numbers in place')
    args = ap.parse_args()
    rep = Report()
    docs = ROOT / 'docs'
    files = sorted(docs.glob('*.md')) + sorted(docs.glob('*.tex'))
    for path in files:
        check = check_md if path.suffix == '.md' else check_tex
        new = check(path, args.fix, rep)
        if args.fix and new != path.read_text(encoding='utf-8'):
            path.write_text(new, encoding='utf-8')
    unresolved = rep.problems - rep.fixed
    if args.fix:
        print(f'{rep.fixed} fixed, {unresolved} left')
        return 1 if unresolved else 0
    print(f'{rep.problems} problem(s)' if rep.problems else 'all links ok')
    return 1 if rep.problems else 0


if __name__ == '__main__':
    sys.exit(main())
