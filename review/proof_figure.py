"""Produce the single-page diagram from the Span ledger and compiled Lean terms.

Run from the project root after 'lake build'.  The generator only edits the
marked part of Alpoge.tex with --write.  The committed TeX needs no generator.
"""
import argparse
import json
import re
from pathlib import Path
import subprocess
import span
from span.lean_deps import transitive_reduce_edges

root = Path(__file__).resolve().parents[1]
here = root / 'review'
paper = here / 'Alpoge.tex'
data = json.loads((here / 'Alpoge.lea').read_text())
options = argparse.ArgumentParser(description=__doc__)
options.add_argument('--write', action='store_true')
args = options.parse_args()
labels = {row['id'].split(':')[1]: row['paper_ids'][0] for row in data['entries']}
objects = {v.id: v for v in span.parse_paper(str(paper))}
assert set(labels.values()) == set(objects)
names = {r['id'].split(':')[1]: r['lean_decls'][0] for r in data['entries']}

# Twelve intermediate declarations keep the two uses of the trace distinct.
extra = {
    'gram': ('Kuz.incomplete_gram', 'ConstantTransform'),
    'mixed': ('Kuz.prime_pairings', 'MixedIdentity'),
    'mean': ('Dirichlet.mean_square', 'MeanSquare'),
    'twist': ('Dirichlet.twisted_mean', 'Twisted'),
    'zeta': ('OneLine.reciprocal_bound', 'Reciprocal'),
    'basis': ('Kuz.Hyperbolic.basis', 'GaussianSeparation'),
    'tracebasis': ('Kuz.ModeBasis.trace_formula', 'BasisDensity'),
    'zeros': ('Kuz.ModeBasis.completion', 'BasisDensity'),
    'basislimit': ('Kuz.ModeBasis.density', 'BasisDensity'),
    'formula': ('Density.Explicit.HeckeData.formula', 'ExplicitFormula'),
    'combine': ('Density.Explicit.HeckeData.harmonic', 'ExplicitFormula'),
    'average': ('Density.harmonic_one_level', 'TracePowers'),
}
sources = {}
for key, (name, module) in extra.items():
    names[key] = 'Maass.' + name
    file = 'Maass/' + module + '.lean'
    src = (root / file).read_bytes()
    assert src == subprocess.check_output(['git', 'show', data['revision'] + ':' + file], cwd=root)
    [node] = [v for v in span.parse_lean_sources([str(root / file)]) if names[key] in v.decls]
    [lineno] = [n for n,line in enumerate(src.decode().splitlines(),1)
                if re.match(r'^(?:lemma|theorem)\s+(?:\w+\.)*' +
                            re.escape(name.split('.')[-1]) + r'\b', line)]
    sources[key] = file + r'\#L' + str(lineno)

# The layout and short captions are editorial. Span reduces the actual
# dependencies. No hand-entered edges are needed for the figure.
nodes = {
    'gram': (38, 63, 72, 'Eisenstein|inner products'),
    'mixed': (122, 63, 76, 'Mixed|pairings'),
    'mean': (340, 13, 106, 'Dirichlet polynomial|mean square'),
    'twist': (340, 63, 106, 'Twisted mean|square'),
    'zeta': (218, 63, 96, 'Reciprocal zeta|bound'),
    'moduli': (139, 127, 79, 'Kloosterman|sums'),
    'osc': (223, 127, 77, 'Cosine kernel'),
    'primes': (304, 127, 75, 'Eisenstein|prime sum'),
    'mertens': (386, 127, 74, 'Weighted|prime sum'),
    'tracebasis': (90, 194, 125, 'Kuznetsov identity|for a given basis'),
    'average': (242, 194, 116, 'Averaging the|prime-power sums'),
    'formula': (368, 194, 105, 'Explicit formula|for one form'),
    'basis': (46, 253, 88, 'Construction of|the Hecke basis'),
    'combine': (256, 253, 111, 'Density from the trace|and explicit formula'),
    'zeros': (373, 253, 99, 'Completion and|lists of zeros'),
    'trace': (97, 318, 144, 'Level-one Kuznetsov|at prime powers'),
    'basislimit': (299, 318, 148, 'Density for a given basis|with its own zero lists'),
    'density': (209, 385, 201, 'Harmonic one-level density'),
    'pole': (50, 469, 97, 'Local contour|factor'),
    'exp': (157, 469, 97, 'Exponential|remainder'),
    'three': (264, 469, 97, 'Three failed|decay estimates'),
    'bessel': (371, 469, 97, 'Bessel|expansion'),
}
assert set(nodes) == set(names)
ids = {name: key for key, name in names.items()}
result = subprocess.run(['lake','env','lean','--run','review/ProofGraph.lean',*names.values()],
                        cwd=root, text=True, check=True, stdout=subprocess.PIPE)
reach = {(ids[a], ids[b]) for a,b in map(str.split, result.stdout.splitlines())}
edges = transitive_reduce_edges(reach)
isolated = set(nodes) - {key for edge in reach for key in edge}
assert isolated == {'pole', 'exp', 'three', 'bessel'}
assert all(nodes[u][1] < nodes[v][1] for u,v in edges), 'Update the layout for new dependencies'
report = {'revision': data['revision'], 'paper_ids': labels, 'lean_decls': names,
          'direction': 'input to result', 'reachable_pairs': sorted(reach),
          'displayed_edges': sorted(edges), 'isolated': sorted(isolated)}
text = paper.read_text()
start, end = '% BEGIN SPAN GRAPH', '% END SPAN GRAPH'
lines = []
for key, (x,y,width,title) in nodes.items():
    style = 'helper'
    if key in labels:
        ref = labels[key]
        title = objects[ref].kind.capitalize() + r'~\ref{' + ref + '}|' + title
        style = 'auditnode' if key in isolated else 'resultnode'
        if key == 'density':
            style = 'mainnode'
    else:
        title = r'\src{' + sources[key] + r'}{\shortstack{' + title + '}}'
    label = title.replace('|',r'\\')
    lines.append(r'\node[' + style + ',minimum width=' + str(width) + 'pt] (' +
                 key + ') at (' + str(x) + ',' + str(y) + ') {' + label + '};')
for u,v in sorted(edges):
    xs,ys,ws,_ = nodes[u]
    xt,yt,wt,_ = nodes[v]
    incoming = sorted([a for a,b in edges if b==v], key=lambda k:nodes[k][0])
    outgoing = sorted([b for a,b in edges if a==u], key=lambda k:nodes[k][0])
    def offset(width, keys, target):
        return round(0.81 * width * ((keys.index(target)+0.5)/len(keys)-0.5),2)
    # Spread the three long connections into the gaps between nearby boxes.
    startx, endx = {
        ('mixed','tracebasis'): (-29,0),
        ('tracebasis','trace'): (6,29),
        ('tracebasis','basislimit'): (25,-67),
    }.get((u,v), (offset(ws,outgoing,v), offset(wt,incoming,u)))
    def port(key,side,x):
        return '([xshift='+str(x)+'pt]'+key+'.'+side+')'
    lines.append(r'\draw[dependency] ' + port(u,'south',startx) + ' -- ' + port(v,'north',endx) + ';')
chunk = '\n'.join(lines)
prefix, tail = text.split(start)
old, suffix = tail.split(end)
new = '\n' + chunk + '\n'
graph = here / 'proof-graph.json'
if args.write:
    paper.write_text(prefix + start + new + end + suffix)
    graph.write_text(json.dumps(report, indent=2, sort_keys=True)+'\n')
else:
    assert old == new, 'Stale diagram. Regenerate with --write.'
    assert json.loads(graph.read_text()) == json.loads(json.dumps(report))
print(len(labels), 'numbered results,',len(extra),'intermediate declarations,',len(reach),
      'reachable pairs,',len(edges),'displayed arrows,',len(isolated),'independent checks.')
