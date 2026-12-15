# Low-lying zeros of level-one Maass forms

This project checks the proof in Levent Alpoge and Steven J. Miller, [*Low-lying zeroes of Maass form L-functions*, arXiv 1301.5702v2](https://arxiv.org/abs/1301.5702v2). Equation numbers refer to that version. The [journal article](https://doi.org/10.1093/imrn/rnu012) uses different numbering.

**The proof as written fails.** Lean refutes three uniform estimates in Lemma 3.6 and the expansion in Lemma 3.7. It also checks the errors in Proposition 3.3 and several intermediate steps. Pages 4–7 of the [mathematical review](review/Alpoge.pdf) give a proposed replacement argument for the intended harmonic version of Theorem 1.2.

## Progress on Theorem 1.2

Lean proves the [limit on the arithmetic side](Maass/TracePowers.lean#L575) **unconditionally** for the stated weights and test functions. This is a theorem about explicit sums and integrals. It proves that the mass has a positive leading coefficient and that the prime, prime-square and higher-power error terms vanish after normalization. The prime-square correction contributes $\phi(0)/2$.

The [harmonic density theorem for zeros](Maass/BasisDensity.lean#L86) **remains conditional**. Lean proves the limit $\widehat\phi(0)+\phi(0)/2$ for real $T\to\infty$ and along odd integers, for Fourier support in $(-r,r)$ with $r=2-2/(2M+1)$ and $M\ge4$. The outstanding input is a [Hilbert basis of the level-one cusp space](Maass/BasisDensity.lean#L16) with [continuous automorphic representatives](Maass/BoundedModes.lean#L114) of definite parity satisfying the Hecke relations and the first Bessel mode for real spectral parameters. A [further reduction](KUZNETSOV.md#the-spectral-parameter-and-the-first-mode) constructs such a basis given a [family of bounded symmetric operators](Maass/GaussianOperators.lean) acting by [Gaussian convolution](Maass/RadialConvolution.lean) on continuous cusp waves. The family must have a separating sequence with continuous output. Lean derives [all commutation relations](KUZNETSOV.md#commutation-of-the-gaussian-operators), proves [compactness](KUZNETSOV.md#compactness-in-the-cusp) for that sequence, computes the [first Fourier coefficient](KUZNETSOV.md#from-the-radial-integral-to-the-differential-equation) of this convolution, derives the differential equation and decay, excludes exceptional parameters for these modes and identifies the Bessel solution. Lean then proves [discreteness](Maass/BasisDensity.lean#L57) and uses one choice of zero lists for every admissible window and test.

Lean proves the [geometric side of Kuznetsov](KUZNETSOV.md#the-geometric-calculation) on the standard modular fundamental region. This includes its hyperbolic area measure, tiling of the strip, the square-integrable Poincaré series and the sum over all moduli with the factor $S(1,n;c)/c$. For the paper’s windows, Lean constructs an [admissible height profile](Maass/KLProfile.lean#L113) and proves [pointwise Kontorovich–Lebedev inversion](Maass/KLForward.lean#L232). This gives the spectral product and diagonal for the same profile. The [orbital identity](KUZNETSOV.md#the-orbital-identity) follows by Gaussian integration, Macdonald’s product formula and uniqueness of the Laplace transform. These results prove [all three window identities](Maass/OrbitalWindow.lean#L260). The [bilinear version](Maass/Archimedean.lean#L262) for pairs of height functions avoids the window identities.

For the level-one cusp space, [first_kuznetsov](Maass/FirstMode.lean#L56) derives the prime-power formula from a discrete orthonormal basis represented by Hecke eigenfunctions with the specified first Fourier coefficient. Lean constructs [bounded symmetric Hecke operators](KUZNETSOV.md#the-hecke-operators-on-the-quotient) on the cusp space and identifies their action with the [triangular Hecke sum](KUZNETSOV.md#recovering-the-positive-fourier-coefficients). Its first Fourier coefficient gives every other positive mode of an eigenfunction. Lean proves both [incomplete Eisenstein pairings](KUZNETSOV.md#incomplete-eisenstein-pairings) and derives square integrability of the continuous coefficients. The [mixed pairing](Maass/MixedIdentity.lean#L125) follows by taking a limit at positive frequencies. For frequency zero, the [contour shift](Maass/ZeroEdges.lean) picks up the pole at $s=1$. Its contribution gives the constant function in the [Gram identity](Maass/ConstantTransform.lean#L126) for all compact height tests.

From those geometric hypotheses Lean [derives boundedness](Maass/BoundedModes.lean#L122) using square integrability on the quotient. It constructs the [normalized Fourier restriction for either parity](Maass/AxisInversion.lean#L116) and the completed $L$-functions. It proves the [Euler expansion](Maass/EulerDerivative.lean#L124), obtains [good heights](Maass/AvoidZeros.lean) and [enumerates infinitely many zeros with multiplicity](Maass/InfiniteZeros.lean). These results supply the inputs to the [per-form explicit formula](Maass/ExplicitFormula.lean#L67), including the uniform $O(1/\log T)$ gamma error. The [proof guide](THEOREM12.md#zero-counts-and-contours) explains how the estimates fit together. [Provenance](THIRD_PARTY.md) records the parts adapted from PNT+, zeta23 and lean-DLMF.

Lean constructs the [level-one cusp space](Maass/Incomplete.lean#L187) as the orthogonal complement of the incomplete Eisenstein series. For continuous automorphic representatives, membership is [equivalent to vanishing of the constant Fourier mode](Maass/Incomplete.lean#L232) at every height. [Odd functions on disjoint bands](Maass/OddCusp.lean#L211) prove that this space is infinite-dimensional. The [family construction](Maass/JointKernels.lean#L130) gives a simultaneous basis for a commuting symmetric family with a countable collection of compact operators whose common kernel is zero. [Reflection](Maass/Reflection.lean) acts as a symmetric involution on the cusp space. Its eigenvectors have pointwise parity whenever they have continuous automorphic representatives. Alternatively, given a suitable resolvent kernel and commuting operators, Lean constructs a [countable simultaneous eigenbasis on this space](Maass/OddCusp.lean#L252). The [operator version of the density theorem](Maass/ExplicitFormula.lean#L108) derives all four discreteness conditions, including escape of the spectral parameters. The [proof guide](THEOREM12.md#the-spectral-construction) records which hypotheses still need proofs on the modular surface. [External Lean results](SOURCES.md) lists the exact Spectra revision used and candidate proofs for the remaining steps.

None of these results assumes RH or GRH. A [direct estimate for the Eisenstein prime sum](Maass/PrimeMean.lean#L244) avoids both a density estimate for zeta zeros and a shifted zeta explicit formula.

* [Kloosterman](Maass/Kloosterman.lean#L265) proves $|S(1,n;c)|/c\ll c^{-1/8}$ for every positive modulus by a fourth moment. [StripEstimate](Maass/StripEstimate.lean#L609) proves the necessary short-strip estimates by Cauchy's inequalities on two scales. [Strip](Maass/Strip.lean), [Fourier](Maass/Fourier.lean) and [Kernel](Maass/Kernel.lean) turn them into [bounds for every off-diagonal block](Maass/TracePowers.lean#L527).
* [Reciprocal](Maass/Reciprocal.lean#L406) proves a polylogarithmic bound for the reciprocal of zeta on the line of real part one. [MeanSquare](Maass/MeanSquare.lean), [Mobius](Maass/Mobius.lean) and [Twisted](Maass/Twisted.lean) control the error from a finite Möbius approximation.
* [TracePowers](Maass/TracePowers.lean#L373) uses all prime powers to avoid a uniform bound for the individual Satake parameters. The [two-power alternative](Maass/TracePowers.lean#L356) uses a $p^{1/8}$ bound and needs Kuznetsov only at $1,p,p^2$.
* [Application](Maass/Application.lean) and [Window](Maass/Window.lean) derive properties of the weight. [Mertens](Maass/Mertens.lean) and [PrimePowers](Maass/PrimePowers.lean) handle the Euler terms. [Weyl](Maass/Weyl.lean) recovers a cumulative mass bound and summability from the weighted trace.
* [Density](Maass/Density.lean) and [Theorem12](Maass/Theorem12.lean) supply the basic reductions. [LevelOne](Maass/LevelOne.lean) also records the earlier conditional argument via zeta zeros.

## Run the checks

Install Lean with elan, clone this repository and run the following in the project directory.

```sh
lake exe cache get
lake build
lake env lean --run CheckDependencies.lean
```

The [dependency check](CheckDependencies.lean) follows references in compiled statements and proofs. It checks that the combined theorem uses the residue theorem, the Euler calculation, the gamma estimate, Spectra's operator theorem and the direct prime estimate. It separately verifies that the arithmetic limit has no spectral inputs and that the per-form formula is independent of Kuznetsov. It rejects any unexpected transitive axioms.

The check follows the density theorem through modular tiling, Fourier coefficient extraction, continuous extension from bounded-height tests, the Hilbert space limit, both contour shifts, pointwise inversion and the Gaussian transform of the orbital integral. It tests the independence of the geometric and spectral steps. It also verifies that the simultaneous basis proof uses Spectra's integral operator theorem and is independent of the trace and explicit formulas. The toolchain and dependency revisions are pinned in [lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json). The [counterexamples](Maass.lean#L1328), [sign check](Maass/Typo.lean) and [combined density proof](Maass/ScalarParseval.lean#L146) print their logical dependencies. The expected set is `propext`, `Classical.choice` and `Quot.sound`. The proofs use no numerical input, Riemann hypothesis, project axioms or admitted lemmas. The axiom report lists logical dependencies. It leaves all arguments of a conditional theorem, including its analytic hypotheses, in the type of the theorem.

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

[Proof notes](NOTES.md) explain the mathematics, the precise formulations and the limits of the conclusions. The [current argument](THEOREM12.md#3-the-continuous-prime-sum) bounds the Eisenstein prime sum directly. A missing argument does not by itself imply a false statement.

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
