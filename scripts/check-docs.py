#!/usr/bin/env python3
"""Check that the documentation matches the Lean sources.

* every Lean name in the paper-to-Lean tables of README.md and FORMALIZATION.md
  is printed in Statements.md, which CI regenerates from the compiled proofs;
* every relative link in the Markdown files points at a file in the repository;
* every numbered item of the paper has a row in FORMALIZATION.md;
* lean/modules, lakefile.toml and the files in lean/ list the same modules.
"""
import re
import sys
from pathlib import Path

root = Path(__file__).resolve().parents[1]
bad = []
printed = set(re.findall(r'^### `([^`]+)`', (root / 'Statements.md').read_text(), re.M))
ignore = {'none', 'u', 'tax', 'k', 'q'}

for doc in ('README.md', 'FORMALIZATION.md'):
    text = (root / doc).read_text()
    for link in re.findall(r'\]\((?!https?://|#)([^)#]+)', text):
        if not (root / link).exists():
            bad.append(f'{doc}: broken link {link}')
    for row in re.findall(r'^\|.*\|$', text, re.M):
        for name in re.findall(r"`([A-Za-z][\w.']*)`", row):
            if name not in ignore and not any(p == name or p.endswith('.' + name) for p in printed):
                bad.append(f'{doc}: unknown Lean name {name}')

tex = (root / 'cycles-large-girth-paper.tex').read_text()
kinds = {'theorem': 'Theorem', 'corollary': 'Corollary', 'lemma': 'Lemma', 'proposition': 'Proposition'}
items = [f'{kinds[k]} {i}' for i, k in enumerate(
    re.findall(r'\\begin\{(theorem|corollary|lemma|proposition)\}', tex), 1)]
guide = (root / 'FORMALIZATION.md').read_text()
for item in items:
    if not re.search(r'^\| ' + item + r' \|', guide, re.M):
        bad.append(f'FORMALIZATION.md: no row for {item}')

modules = (root / 'lean/modules').read_text().split()
roots = re.findall(r'"(\w+)"', (root / 'lakefile.toml').read_text().split('roots = [')[1])
files = sorted(p.stem for p in (root / 'lean').glob('*.lean'))
if modules != roots or sorted(modules) != files:
    bad.append('lean/modules, lakefile.toml and lean/*.lean disagree')

if bad:
    print('\n'.join(bad), file=sys.stderr)
    sys.exit(1)
print(f'{len(items)} numbered items, {len(modules)} modules and all links and Lean names check out.')
