# Low-lying zeros of level-one Maass forms

This project checks the proof in Levent Alpoge and Steven J. Miller, [*Low-lying zeroes of Maass form L-functions*, arXiv 1301.5702v2](https://arxiv.org/abs/1301.5702v2). Equation numbers refer to that version. The [journal article](https://doi.org/10.1093/imrn/rnu012) uses different numbering.

**The proof as written fails.** Lean refutes three uniform estimates in Lemma 3.6 and the expansion in Lemma 3.7. It also checks the errors in Proposition 3.3 and several intermediate steps. Pages 4–7 of the [mathematical review](review/Alpoge.pdf) give a proposed replacement argument for the intended harmonic version of Theorem 1.2.

## Progress on Theorem 1.2

Lean proves the **conditional harmonic density theorem** [`Maass.Density.harmonic_one_level`](Maass/TracePowers.lean#L474). Given the displayed hypotheses, the denominator is eventually nonzero and the average tends to $\widehat\phi(0)+\phi(0)/2$ for Fourier support in $(-r,r)$, where $r=2-2/(2M+1)$ and $M\ge4$. Lean checks both the limit over real $T$ and its restriction to odd integers. The zeros may lie off the critical line. The [proof guide](THEOREM12.md) lists the work still needed to apply this result to the actual Maass spectrum.

One arithmetic step is now unconditional. The [fourth-moment argument](Maass/Kloosterman.lean#L265) gives $|S(1,n;c)|/c\ll c^{-1/8}$ for **every** positive modulus. A [sharper small-argument estimate](Maass/Kernel.lean#L255) makes the sum over moduli converge with this saving. The argument avoids Weil's bound and retains the full support range.

* [TracePowers](Maass/TracePowers.lean) averages higher prime powers by using Kuznetsov at all prime powers. This proof avoids an individual $p^{1/8}$ bound for the Euler parameters.
* [Application](Maass/Application.lean) derives the weight conditions, checks zeta multiplicities, and controls distant zeros. Its [alternative proof](Maass/Application.lean#L465) uses the $p^{1/8}$ bound and needs Kuznetsov only at $1,p,p^2$. [LevelOne](Maass/LevelOne.lean) assembles that reduction.
* [Window](Maass/Window.lean), [Strip](Maass/Strip.lean), [Fourier](Maass/Fourier.lean) and [Kernel](Maass/Kernel.lean) handle the spectral weight, contour shift, moments and oscillatory integral.
* [Mertens](Maass/Mertens.lean) and [PrimePowers](Maass/PrimePowers.lean) control the Euler terms and identify the prime-square correction.
* [Weyl](Maass/Weyl.lean) recovers a cumulative mass bound and summability from the weighted trace. [Density](Maass/Density.lean) and [Theorem12](Maass/Theorem12.lean) combine the estimates and take the limit.

## Run the checks

Install Lean with elan, clone this repository and run the following in the project directory.

```sh
lake exe cache get
lake build
```

The toolchain and dependency revisions are pinned in [lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json). The [counterexamples](Maass.lean#L1328), [sign check](Maass/Typo.lean) and [final density proof](Maass/TracePowers.lean#L493) print their logical dependencies. The expected set is `propext`, `Classical.choice` and `Quot.sound`. The proofs use no numerical input, Riemann hypothesis, project axioms or admitted lemmas. The axiom report lists logical dependencies. It leaves all arguments of a conditional theorem, including its analytic hypotheses, in the type of the theorem.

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

[Proof notes](NOTES.md) explain the mathematics, the precise formulations and the limits of the conclusions. The replacement argument bounds the Eisenstein prime sum conditionally on zeta estimates and an explicit formula. A missing argument does not by itself imply a false statement.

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
