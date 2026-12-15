# Manuscript and verification

[Harmonic one-level density for Maass forms of level one](Alpoge.pdf) uses the harmonic normalization throughout. The [introduction](Alpoge.pdf#page=2) explains why support beyond one distinguishes the three symmetry predictions and how the proof avoids RH and GRH. The proof of the density limit is in Sections 2–5. Section 6 gives the spectral construction. [Section 7](Alpoge.pdf#page=18) separates five serious errors or gaps from eighteen local corrections. It distinguishes Liu and Qi's earlier observation from our checks and gives no claim of priority.

The critique follows [the published IMRN article](https://doi.org/10.1093/imrn/rnu012). The journal PDF links use the 24-page edition beginning on p. 2678 and may require a subscription. The [comparison of versions](IMRN-comparison.pdf) ([source](IMRN-comparison.tex)) maps the 23 items to the freely available preprint. The Mathematica code for the published Figure 1 is in the [arXiv v2 TeX source](https://arxiv.org/src/1301.5702v2).

The reference copy is [Alpoge.tex](Alpoge.tex). It is self-contained. The ten right-hand links in the PDF are generated from the curated [Span ledger](Alpoge.lea) and point to the Lean revision `ce1c641c34ce6425e609a6d41093ede483c0dfcd`. GitHub requires access to the private repository. The [alignment report](ALIGNMENT.md) lists the same files and declarations by relative path. The [compiled signatures and axiom lists](lean-types.txt) can also be read offline.

The separately packaged source archive also includes a SHA-256 inventory and the verification logs in `review/verification/`. It omits Git history, downloaded dependencies and build caches. The Git revision checks in `check_pdf.py` and `links.py` require a checkout containing the pinned commit.

## Rebuilding the paper

From the root of the Lean project, with TeX Live 2026, LuaLaTeX and the TeX Gyre Pagella fonts available, run

```sh
latexmk -lualatex -outdir=review/build -interaction=nonstopmode -halt-on-error review/Alpoge.tex
cp review/build/Alpoge.pdf review/Alpoge.pdf
python3 review/check_pdf.py review/Alpoge.pdf
```

The last command uses pypdf. It checks every linked contents entry, the 22 links to results and intermediate steps in the diagram, each named result's PDF page and printed source destination, tests internal destinations and checks the existence of every pinned path and line against Git. It does not test network access. A PDF-only rebuild needs neither Span nor Lean.

## Checking the proofs and the paper links

Install the toolchain in [lean-toolchain](../lean-toolchain) with elan. Use the checked-in Lake manifest. Install [Span](https://github.com/pachterlab/span) 0.2.0 or put its checkout on the Python module search path. This manuscript was checked with the Pachter Lab checkout at `bbcac7cd2ebfad7b3a858181779fb360f20c425c`. The available Dragon’s Teeth checkout was `7f10a6bc7c5c044181e5ed481dc687104eabdcc6`. Its wrapper targets Span 0.2.0 but lists a different revision, `77f48f01b05bab6c724b098923c32c95df586f00`. The local 0.2.0 passed the wrapper's version and structural checks.

```sh
lake build
lake env lean --run CheckDependencies.lean
python3 review/check_span.py
lake env lean review/build/Verify.lean > review/build/lean-types.txt
diff -u review/lean-types.txt review/build/lean-types.txt
```

The Span driver gives the source parser the files named in the ledger. It creates an ephemeral view of the Lake project for the native statement-order check and writes the generated ledger and spines under `review/build/span/`. The curated ledger is not a generated file. Add `--dragons /path/to/dragons_teeth` to run the per-file structural checks, and `--proofs` to recompile the source files and check the transitive axiom lists individually. For a new proof revision update the ledger only after reviewing the new statements. Then run `python3 review/links.py --write` and rerun the checks. Changes to statements or proofs call for fresh mathematical comparison.

## Figure 1

The [proof diagram](Alpoge.pdf#page=5) follows the ledger method in [Pachter, Optimal pebbling of the hypercube, pp. 7–8](https://arxiv.org/pdf/2606.01685v2#page=7). The [generator](proof_figure.py) reads the ten curated Span mappings and selects twelve intermediate declarations. The [Lean program](ProofGraph.lean) traverses compiled project constants in types and proof terms, including private helpers. The Python code applies Span’s transitive reduction. The [graph data](proof-graph.json) record the 59 reachable ordered pairs and the 19 arrows retained. Four declarations are isolated in this selection. Positions, short titles and where the lines enter the boxes are editorial choices.

With the Lean project built and Span on the Python search path, run

```sh
python3 review/proof_figure.py
```

To regenerate the embedded TikZ and graph data, add `--write`. The script checks the paper labels and qualified declaration names. Check the mathematical wording of captions and the printed layout by inspection after any change. A PDF-only rebuild uses the embedded figure.

### README diagram

The [light](proof-light.svg) and [dark](proof-dark.svg) versions of Figure 1 use the same arrows and labels as the manuscript. The [renderer](readme_figure.py) reads the graph data, the Span ledger, the captions in the TeX source and the numbered destinations in the PDF. It adjusts the spacing for a browser. With Python 3.9 or newer and pypdf installed, run the following from the project root after rebuilding the paper.

    python3 review/readme_figure.py --write
    python3 review/readme_figure.py

The second command checks the committed diagrams without modifying them.

## Figure 2

[Figure 2 on page 22](Alpoge.pdf#page=22) shows an admissible replacement weight and the negative values of Alpöge and Miller’s original auxiliary function. The same panels appear in the [standalone figure](weight-figure/weight.pdf). The discussion in items 5 and 6 of Section 7.2.1 gives the two evaluations at the same spectral parameter and the exact sign argument. The [calculation](weight-figure/curves.py) uses an explicit smooth bump for the construction in Proposition 7.3. See the [data and reproduction notes](weight-figure/README.md).

The TeX source contains the two plots at full size. From the project root run the following commands to regenerate their coordinates and check that the embedded panels match.

    python3 review/weight-figure/curves.py
    python3 review/weight-figure/embed.py

Use the --write option of embed.py after changing the underlying figure. The caption is edited in the manuscript.

## Numerical examples

The [numerical illustrations](check.py) are separate from the proof. With mpmath 1.3.0 run

```sh
python3 review/check.py | diff -u review/checks.txt -
```

The example for Lemma 3.6 uses the same scale sequence and frequency as the proof, with a concrete smooth bump on the required support. The Bessel values illustrate the large-argument and turning-point computations. The check of Alpöge and Miller’s Figure 1 uses exact integer arithmetic for the sign and quadrature for the two plotted normalizations. None of these computations supplies a premise to Lean.
