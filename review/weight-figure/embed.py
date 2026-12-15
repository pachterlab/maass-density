"""Verify the embedded two-panel TikZ figure or refresh it with --write."""
from pathlib import Path
import argparse

here = Path(__file__).resolve().parent
paper = here.parent / 'Alpoge.tex'
args = argparse.ArgumentParser(description=__doc__)
args.add_argument('--write', action='store_true')
options = args.parse_args()
start, end = '% BEGIN WEIGHT PANELS', '% END WEIGHT PANELS'
source = paper.read_text()
assert source.count(start) == source.count(end) == 1
before, rest = source.split(start)
old, after = rest.split(end)
# Group the coordinate pairs for a more compact self-contained manuscript.
coords = (here / 'curves.tex').read_text().strip().splitlines()
lines = []
for line in coords:
    if line.startswith('(') and lines[-1].endswith('--') and len(lines[-1]) < 86:
        lines[-1] += ' ' + line
    else:
        lines.append(line)
panels = (here / 'panels.tex').read_text()
panels = panels[panels.index(r'\begingroup'):]
assert panels.count(r'\input{curves.tex}') == 1
new = '\n' + panels.replace(r'\input{curves.tex}', '\n'.join(lines)).strip() + '\n'
if options.write:
    paper.write_text(before + start + new + end + after)
else:
    assert old == new, 'Stale figure. Regenerate the curves, then rerun embed.py --write.'
print('Figure 2 matches the standalone TikZ panels and coordinates.')
