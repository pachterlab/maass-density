"""From the curated Span ledger, verify declarations and update PDF destinations.
Run from the root of the Lean checkout. This never changes Lean sources.
"""
import argparse
from pathlib import Path
import json
import re
import subprocess
import span

project = Path(__file__).resolve().parents[1]
paper = project / 'review/Alpoge.tex'
ledger = json.loads(paper.with_suffix('.lea').read_text())
revision = ledger['revision']
base = 'https://github.com/pachterlab/maass-density/blob/' + revision
args = argparse.ArgumentParser()
args.add_argument('--write', action='store_true', help='replace the generated link block')
args.add_argument('--probe', type=Path, help='write Lean signature/axiom checks')
opt = args.parse_args()
names = []
links = []
covered = set()
tex = paper.read_text()
nodes = {n.id: n for n in span.parse_paper(str(paper))}
for row in ledger['entries']:
    (label,) = row['paper_ids']
    (name,) = row['lean_decls']
    path = row['file']
    source = project / path
    assert label not in covered and name not in names
    entry = nodes[label]
    assert entry.statement and entry.kind == row['kind']
    assert tex.count(r'\label{' + label + '}') == 1
    assert tex.count(r'\lean{' + label + '}') == 1
    assert re.search(r'\\label\{' + re.escape(label) + r'\}\s*\\lean\{' + re.escape(label) + r'\}',tex)
    pinned = subprocess.check_output(['git','show',revision + ':' + path], cwd=project)
    assert source.read_bytes() == pinned, 'Proof file differs from linked revision: ' + path
    (node,) = [n for n in span.parse_lean_sources([str(source)]) if name in n.decls]
    assert span.kinds_compatible(entry.kind, node.kind)
    (line,) = [i for i,s in enumerate(source.read_text().splitlines(),1)
               if re.match(r'^(?:theorem|lemma)\s+' + re.escape(name.split('.')[-1]) + r'\b', s)]
    links.append(r'\anchor{' + label + '}{' + path + r'\#L' + str(line) + '}')
    print(f'{label:15s} Alpoge.tex:{entry.line:<4} {path}:{line}  {name}')
    covered.add(label)
    names.append(name)
assert covered == set(nodes), set(nodes) ^ covered
start, end = '% BEGIN SPAN LINKS', '% END SPAN LINKS'
prefix, tail = tex.split(start)
old, suffix = tail.split(end)
new = '\n' + r'\newcommand{\repourl}{' + base + '/}\n' + '\n'.join(links) + '\n'
if opt.write:
    paper.write_text(prefix + start + new + end + suffix)
else:
    assert old == new, 'Stale links, run with --write'
if opt.probe:
    opt.probe.write_text('import Maass\nimport Maass.Unconditional\n\n' +
                         ''.join(f'#check {n}\n#print axioms {n}\n' for n in names))
