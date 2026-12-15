"""Check the curated ledger using Span and, optionally, Dragon's Teeth.

Run from the repository root. A temporary input tree presents the two Lake
root imports together without indexing unrelated files or changing the project.
"""
import argparse
import collections
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parents[1]
review = root / 'review'
build = review / 'build'
build.mkdir(exist_ok=True)
opts = argparse.ArgumentParser()
opts.add_argument('--dragons', type=Path, help='checkout of pachterlab/dragons_teeth')
opts.add_argument('--proofs', action='store_true', help='also compile each selected Lean source via Dragon’s Teeth')
args = opts.parse_args()
os.chdir(root)
if args.proofs and not args.dragons:
    opts.error('--proofs requires --dragons')
py = [sys.executable, '-B']
ledger = json.loads((review/'Alpoge.lea').read_text())
sources = collections.defaultdict(list)
for row in ledger['entries']:
    sources[row['file']].append(row)
subprocess.run(py + ['review/links.py','--probe','review/build/Verify.lean'],check=True)
with tempfile.TemporaryDirectory(prefix='span-',dir=build) as tmp:
    path = Path(tmp)
    lean = path / 'lean'
    (lean / 'Maass').mkdir(parents=True)
    for file in sources:
        dst = lean / ('Maass.Unconditional.lean' if file == 'Maass/Unconditional.lean' else file)
        dst.symlink_to(root / file)
    for cfg in ['lakefile.toml','lean-toolchain','lake-manifest.json','.lake']:
        (lean/cfg).symlink_to(root/cfg)
    command = py + ['-m','span','build','--project',str(path),
                     '--paper','review/Alpoge.tex','--ledger','review/Alpoge.lea',
                     '--out','review/build/span','--decls']
    subprocess.run(command,check=True)
    summary = json.loads((build/'span/Alpoge.lea').read_text())['summary']
    if summary['coherent'] != len(ledger['entries']) or summary['paper_half'] or summary['incoherent']:
        sys.exit('Ledger coverage mismatch')
if args.dragons:
    skills = args.dragons.resolve()/'skills'
    for file, rows in sources.items():
        labels = [v for r in rows for v in ['--label',r['paper_ids'][0]]]
        run = subprocess.run(py+[str(skills/'paper-lean-alignment/scripts/check_alignment.py'),
                            '--paper','review/Alpoge.tex','--lean',file,'--ledger','review/Alpoge.lea']+labels,
                            stdout=subprocess.PIPE, text=True,check=True)
        (build/('alignment-'+Path(file).stem+'.json')).write_text(run.stdout)
        print('Alignment PASS', file)
        if args.proofs:
            names = [v for r in rows for v in ['--declaration',r['lean_decls'][0]]]
            subprocess.run(py+[str(skills/'lean-formalization/scripts/check_proof.py'),
                               file,'--timeout','900']+names,check=True)
