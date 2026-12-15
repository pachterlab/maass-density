# Low-lying zeros of level-one Maass forms

This project checks the proof in Levent Alpoge and Steven J. Miller, [*Low-lying zeroes of Maass form L-functions*, arXiv 1301.5702v2](https://arxiv.org/abs/1301.5702v2). Equation numbers refer to that version. The [journal article](https://doi.org/10.1093/imrn/rnu012) uses different numbering.

**The proof as written fails.** Lean refutes three uniform estimates in Lemma 3.6 and the expansion in Lemma 3.7. It also checks the errors in Proposition 3.3 and several intermediate steps. Pages 4–7 of the [mathematical review](review/Alpoge.pdf) give a proposed replacement argument for the intended harmonic version of Theorem 1.2.

## Progress on Theorem 1.2

Lean verifies a **conditional reduction** to [explicit analytic hypotheses](Maass/Theorem12.lean#L261). The [final theorem](Maass/Theorem12.lean#L290) gives the orthogonal limit $\widehat\phi(0)+\phi(0)/2$ for odd $T$ throughout the requested support range. It allows zeros off the critical line. Establishing those hypotheses for the actual level-one Maass spectrum is still open in this formalization.

The [proof guide](THEOREM12.md) separates the checked steps from the remaining work. The four new modules are independent of the counterexamples.

* [Mertens](Maass/Mertens.lean) proves the log-weighted prime asymptotic and its smooth version from mathlib.
* [Kernel](Maass/Kernel.lean) derives the oscillatory integral estimate from vanishing moments and an absolute moment bound.
* [Density](Maass/Density.lean) controls both prime sums, the spectral mass and the weighted explicit formula.
* [Theorem12](Maass/Theorem12.lean) proves the shifted test bound, identifies the prime-square constant and combines the estimates.

## Run the checks

Install Lean with elan, clone this repository and run the following in the project directory.

```sh
lake exe cache get
lake build
```

The toolchain and dependency revisions are pinned in [lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json). The [checks in the library](Maass.lean#L1328) and [the separate sign check](Maass/Typo.lean) print the logical dependencies of the main checks. The expected set is `propext`, `Classical.choice` and `Quot.sound`. The proofs use no numerical input, Riemann hypothesis, project axioms or admitted lemmas. The axiom report lists logical dependencies. It leaves all arguments of a conditional theorem, including its analytic hypotheses, in the type of the theorem.

## Checks of the printed proof

| Paper | Formal result | Scope |
|---|---|---|
| [Lemma 3.6, (3.19)](https://arxiv.org/pdf/1301.5702v2#page=12) | [`lemma36_false`](Maass.lean#L1257) | A single admissible weight violates (2), (3) and (4) for arbitrarily large odd scales. Part (1) remains separate. |
| [Lemma 3.7, (3.28)](https://arxiv.org/pdf/1301.5702v2#page=14) | [`Bessel.lemma37_false`](Maass/Bessel.lean#L202) | No choice of complex leading constant or uniform error constant works, even after imposing an arbitrary lower bound on the order parameter. |
| [Proposition 3.3, (3.3)](https://arxiv.org/pdf/1301.5702v2#page=9) | [`clockwise`](Maass.lean#L589), [`multiplier_false`](Maass.lean#L614) | The local residue multiplier is $2iT^2 k^2$ for odd $T$. No fixed $c_2$ gives the proposed $c_2 T(-1)^k k^2$. |
| [Proposition 3.3, (3.3)](https://arxiv.org/pdf/1301.5702v2#page=9) | [`proposition33_error` and `proposition33_incompatible`](Maass.lean#L1268) | The entire second sum fails the exponential bound for unrestricted $X>0$, with either choice of signs. Both printed equalities cannot hold together for any nonzero $c_2$. |
| [(3.9)](https://arxiv.org/pdf/1301.5702v2#page=10) | [`denominator_zero`](Maass/Typo.lean#L9) | At $k=1,T=3$ the middle fraction has a zero denominator while the sine ratio is 2. This appears to be a sign typo. |
| [(3.12)](https://arxiv.org/pdf/1301.5702v2#page=11) | [`equation312_false`](Maass.lean#L1301) | The real parts after pairing positive and negative orders have incompatible first derivatives at zero. For all sufficiently large odd $T$ the identity fails somewhere in $0<X\le T$. |
| [(3.16)](https://arxiv.org/pdf/1301.5702v2#page=11) | [`taylor_fails`](Maass.lean#L1203) | Neither omission of a factorial can be absorbed in the fourth-order remainder. |
| [Theorem 2.3](https://arxiv.org/pdf/1301.5702v2#page=8) | [`constant_admitted`](Maass.lean#L1098) | The stated strip bound admits the constant function 1. Its diagonal integrand is nonintegrable. |
| [(4.4)](https://arxiv.org/pdf/1301.5702v2#page=16) | [`split_fails`](Maass.lean#L1157) | Arbitrarily large odd $T$ admit primes in the last range with $4\pi\sqrt p>T$. This breaks the application of Proposition 3.1. |

[Proof notes](NOTES.md) explain the mathematics, the precise formulations and the limits of the conclusions. In particular, the Eisenstein estimate remains an open proof obligation here. A missing argument does not by itself imply a false statement.

## Other files

* [Maass.lean](Maass.lean) contains the Fourier construction, sums, residue computation, Laplace transform and checks of the other steps.
* [Maass/Bessel.lean](Maass/Bessel.lean) gives a self-contained test of the imaginary-order formula starting from the defining series.
* [review/Alpoge.tex](review/Alpoge.tex) and [review/Alpoge.pdf](review/Alpoge.pdf) record the earlier analytic review. Its numerical examples use different paths from some of the Lean proofs.
* [review/check.py](review/check.py) reproduces [the numerical checks](review/checks.txt) with Python and mpmath 1.3.0. The [hashes](review/source-sha256.txt) identify the copies used in that review. The external papers themselves are not bundled.

To reproduce the numerical checks and rebuild the report with pdfLaTeX, run

```sh
cd review
python3 check.py | diff -u checks.txt -
latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=build Alpoge.tex
```
