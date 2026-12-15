<h1 align="center">Harmonic one-level density<br>for Maass forms of level one</h1>

<p align="center"><em>Alan Smithee</em></p>

<h2 align="center"><a href="review/Alpoge.pdf">Read the manuscript (PDF, 25 pages)</a></h2>

<p align="center">
  <a href="review/Alpoge.tex">LaTeX source</a> &nbsp;·&nbsp;
  <a href="Maass/Unconditional.lean#L28">Lean proof</a> &nbsp;·&nbsp;
  <a href="review/ALIGNMENT.md">Paper and Lean correspondence</a> &nbsp;·&nbsp;
  <a href="review/README.md">Reproduce the results</a>
</p>

How many zeros of a Maass $L$-function should one expect within a few mean spacings of the central point? For the harmonic average over even and odd forms of level one, we prove the prediction for the full orthogonal group. The proof is formalized in Lean and requires neither RH nor GRH.

<a href="review/Alpoge.pdf#page=5">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="review/proof-dark.svg">
    <img width="100%" src="review/proof-light.svg" alt="Figure 1. The prime-power Kuznetsov formula and the density result for a fixed basis give Theorem 1.1. The four checks of Alpöge and Miller below the line are independent of this proof.">
  </picture>
</a>

**Figure 1.** Each arrow points from an input to a result that uses it. The [Span ledger](review/Alpoge.lea) pairs the ten numbered statements with their Lean proofs. [Download the PDF](https://github.com/pachterlab/maass-density/raw/refs/heads/main/review/Alpoge.pdf) to follow the links in all 22 boxes on page 5.

## The main result

For an admissible spectral weight with a zero of order at least $2M$, where $M\geq 4$, [Theorem 1.1](review/Alpoge.pdf#page=4) gives the limit $\widehat\phi(0)+\phi(0)/2$ for even test functions with smooth Fourier transform supported in $(-r,r)$, where $r=2-2/(2M+1)$. At $M=4$ the endpoint is already $16/9$, which allows a single test function to distinguish the three orthogonal symmetry predictions. These predictions agree when the Fourier support lies in $(-1,1)$.

The [proof guide](THEOREM12.md#statement-and-conventions) specifies the harmonic normalization and the admissible weights. The corresponding average with unit weights remains open here.

## What went wrong in the published proof?

[Section 7](review/Alpoge.pdf#page=18) examines Theorem 1.3 of Levent Alpöge and Steven J. Miller’s [*Low-Lying Zeros of Maass Form L-Functions*](https://doi.org/10.1093/imrn/rnu012), published in *International Mathematics Research Notices* (2015), pp. 2678–2701, and [communicated by Peter Sarnak](https://academic.oup.com/imrn/article-pdf/2015/10/2678/1895225/rnu012.pdf#page=1). We distinguish five serious errors or gaps from eighteen local corrections and qualifications.

The [formal counterexamples](#checks-of-the-printed-proof) include three bounds in (50) and the Bessel expansion in (59). [Liu and Qi, Remark A.2](https://arxiv.org/pdf/1908.06348v2#page=19) previously identified the gap in the Eisenstein estimate in (29) and (71). We obtain the required saving by [summing over primes](Maass/PrimeMean.lean#L244) before estimating the error.

The manuscript uses the published numbering throughout. The [two-page comparison](review/IMRN-comparison.pdf) gives the journal and preprint locations for all 23 items, including the formulas cited by their earlier numbers in the pinned Lean sources.

## A guide to the Lean proof

The [level-one Kuznetsov formula](Maass/Unconditional.lean#L18) holds for the first index 1 and every second index $p^j$, including 1, simultaneously for all sufficiently large scales for each admissible window. The proof [constructs the spectral basis](Maass/GaussianSeparation.lean#L108) on the modular surface. One choice of this basis and its zero lists works for every admissible window, test and scale in the density result.

The [arithmetic limit](Maass/TracePowers.lean#L575) proves that the mass has a positive leading coefficient and that the prime, prime-square and higher-power error terms vanish after normalization. The prime-square correction contributes $\phi(0)/2$.

<details>
<summary>Construction of the cusp space and Hecke basis</summary>

Lean constructs the [level-one cusp space](Maass/Incomplete.lean#L187) as the orthogonal complement of the incomplete Eisenstein series. For continuous automorphic representatives, membership is [equivalent to vanishing of the constant Fourier mode](Maass/Incomplete.lean#L232) at every height. [Odd functions on disjoint bands](Maass/OddCusp.lean#L211) prove that this space is infinite-dimensional. The [family construction](Maass/JointKernels.lean#L130) gives a simultaneous basis for a commuting symmetric family with a countable collection of compact operators whose common kernel is zero. [Reflection](Maass/Reflection.lean) acts as a symmetric involution on the cusp space. Its eigenvectors have pointwise parity whenever they have continuous automorphic representatives. Alternatively, given a suitable resolvent kernel and commuting operators, Lean constructs a [countable simultaneous eigenbasis on this space](Maass/OddCusp.lean#L252). The [operator version of the density theorem](Maass/ExplicitFormula.lean#L108) derives all four discreteness conditions, including escape of the spectral parameters. The [proof guide](THEOREM12.md#the-spectral-construction) explains both constructions. [External Lean results](SOURCES.md) records the Spectra revision and the role of each library.

The [Gaussian operators](KUZNETSOV.md#the-gaussian-operators-on-the-modular-surface) preserve the cusp space. Their normalized averages converge on bounded continuous tests, so their common kernel is zero. Lean proves [compactness](KUZNETSOV.md#compactness-in-the-cusp) and [all commutation relations](KUZNETSOV.md#commutation-of-the-gaussian-operators). The [first Fourier coefficient](KUZNETSOV.md#from-the-radial-integral-to-the-differential-equation) satisfies a differential equation with decay. Lean excludes exceptional parameters for these modes, identifies the Bessel solution and derives [discreteness](Maass/BasisDensity.lean#L57).

</details>

<details>
<summary>The Kuznetsov formula and the completion of the L-functions</summary>

Lean proves the [geometric side of Kuznetsov](KUZNETSOV.md#the-geometric-calculation) on the standard modular fundamental region. This includes its hyperbolic area measure, tiling of the strip, the square-integrable Poincaré series and the sum over all moduli with the factor $S(1,n;c)/c$. For the paper’s windows, Lean constructs an [admissible height profile](Maass/KLProfile.lean#L113) and proves [pointwise Kontorovich–Lebedev inversion](Maass/KLForward.lean#L232). This gives the spectral product and diagonal for the same profile. The [orbital identity](KUZNETSOV.md#the-orbital-identity) follows by Gaussian integration, Macdonald’s product formula and uniqueness of the Laplace transform. These results prove [all three window identities](Maass/OrbitalWindow.lean#L260). The [bilinear version](Maass/Archimedean.lean#L262) for pairs of height functions avoids the window identities.

For the level-one cusp space, [first_kuznetsov](Maass/FirstMode.lean#L56) derives the prime-power formula from a discrete orthonormal basis represented by Hecke eigenfunctions with the specified first Fourier coefficient. Lean constructs [bounded symmetric Hecke operators](KUZNETSOV.md#the-hecke-operators-on-the-quotient) on the cusp space and identifies their action with the [triangular Hecke sum](KUZNETSOV.md#recovering-the-positive-fourier-coefficients). Its first Fourier coefficient gives every other positive mode of an eigenfunction. Lean proves both [incomplete Eisenstein pairings](KUZNETSOV.md#incomplete-eisenstein-pairings) and derives square integrability of the continuous coefficients. The [mixed pairing](Maass/MixedIdentity.lean#L125) follows by taking a limit at positive frequencies. For frequency zero, the [contour shift](Maass/ZeroEdges.lean) picks up the pole at $s=1$. Its contribution gives the constant function in the [Gram identity](Maass/ConstantTransform.lean#L126) for all compact height tests.

For this basis Lean [derives boundedness](Maass/BoundedModes.lean#L122) using square integrability on the quotient. It constructs the [normalized Fourier restriction for either parity](Maass/AxisInversion.lean#L116) and the completed $L$-functions. It proves the [Euler expansion](Maass/EulerDerivative.lean#L124), obtains [good heights](Maass/AvoidZeros.lean) and [enumerates infinitely many zeros with multiplicity](Maass/InfiniteZeros.lean). These results supply the inputs to the [per-form explicit formula](Maass/ExplicitFormula.lean#L67), including the uniform $O(1/\log T)$ gamma error. The [proof guide](THEOREM12.md#zero-counts-and-contours) explains how the estimates fit together. [Provenance](THIRD_PARTY.md) records the parts adapted from PNT+, zeta23 and lean-DLMF.

</details>

<details>
<summary>Estimates for the geometric term and the continuous spectrum</summary>

None of these results assumes RH or GRH. A [direct estimate for the Eisenstein prime sum](Maass/PrimeMean.lean#L244) avoids both a density estimate for zeta zeros and a shifted zeta explicit formula.

* [Kloosterman](Maass/Kloosterman.lean#L265) proves $|S(1,n;c)|/c\ll c^{-1/8}$ for every positive modulus by a fourth moment. [StripEstimate](Maass/StripEstimate.lean#L609) proves the necessary short-strip estimates by Cauchy's inequalities on two scales. [Strip](Maass/Strip.lean), [Fourier](Maass/Fourier.lean) and [Kernel](Maass/Kernel.lean) turn them into [bounds for every off-diagonal block](Maass/TracePowers.lean#L527).

* [Reciprocal](Maass/Reciprocal.lean#L406) proves a polylogarithmic bound for the reciprocal of zeta on the line of real part one. [MeanSquare](Maass/MeanSquare.lean), [Mobius](Maass/Mobius.lean) and [Twisted](Maass/Twisted.lean) control the error from a finite Möbius approximation.

* [TracePowers](Maass/TracePowers.lean#L373) uses all prime powers to avoid a uniform bound for the individual Satake parameters. The [two-power alternative](Maass/TracePowers.lean#L356) uses a $p^{1/8}$ bound and needs Kuznetsov only at $1,p,p^2$.

* [Application](Maass/Application.lean) and [Window](Maass/Window.lean) derive properties of the weight. [Mertens](Maass/Mertens.lean) and [PrimePowers](Maass/PrimePowers.lean) handle the Euler terms. [Weyl](Maass/Weyl.lean) recovers a cumulative mass bound and summability from the weighted trace.

* [Density](Maass/Density.lean) and [Theorem12](Maass/Theorem12.lean) supply the basic reductions. [LevelOne](Maass/LevelOne.lean) also records the earlier conditional argument via zeta zeros.

</details>

## Run the checks

Install Lean with elan, clone this repository and run the following in the project directory.

```sh
lake exe cache get
lake build
lake env lean --run CheckDependencies.lean
```

The [dependency check](CheckDependencies.lean) follows references in compiled statements and proofs. It checks that the combined theorem uses the residue theorem, the Euler calculation, the gamma estimate and the direct prime estimate. It separately verifies that the arithmetic limit has no spectral inputs and that the per-form formula is independent of Kuznetsov. It rejects any unexpected transitive axioms.

The check follows the density theorem through modular tiling, Fourier coefficient extraction, continuous extension from bounded-height tests, the Hilbert space limit, both contour shifts, pointwise inversion and the Gaussian transform of the orbital integral. It tests the independence of the geometric and spectral steps. It also verifies that the Gaussian basis proof is independent of the trace and explicit formulas and that the alternative resolvent construction uses Spectra's integral operator theorem. The toolchain and dependency revisions are pinned in [lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json). The [counterexamples](Maass.lean#L1328), [sign check](Maass/Typo.lean) and [two main theorems](Maass/Unconditional.lean) print their logical dependencies. The expected set is `propext`, `Classical.choice` and `Quot.sound`. The proofs use no numerical input, Riemann hypothesis, project axioms or admitted lemmas. The axiom report lists logical dependencies. It leaves all arguments of a conditional theorem, including its analytic hypotheses, in the type of the theorem.

## Checks of the printed proof

| IMRN article | Formal result | Scope |
|---|---|---|
| [Lemma 3.6, (50), p. 2693](https://academic.oup.com/imrn/article-pdf/2015/10/2678/1895225/rnu012.pdf#page=16) | [`lemma36_false`](Maass.lean#L1257) | A single admissible weight violates (2), (3) and (4) for arbitrarily large odd scales. Part (1) remains separate. |
| [Lemma 3.7, (59), p. 2695](https://academic.oup.com/imrn/article-pdf/2015/10/2678/1895225/rnu012.pdf#page=18) | [`Bessel.lemma37_false`](Maass/Bessel.lean#L202) | No choice of complex leading constant or uniform error constant works, even after imposing an arbitrary lower bound on the order parameter. |
| [Proposition 3.3, (34), p. 2689](https://academic.oup.com/imrn/article-pdf/2015/10/2678/1895225/rnu012.pdf#page=12) | [`clockwise`](Maass.lean#L589), [`multiplier_false`](Maass.lean#L614) | The local residue multiplier is $2iT^2 k^2$ for odd $T$. No fixed $c_2$ gives the proposed $c_2 T(-1)^k k^2$. |
| [Proposition 3.3, (34), p. 2689](https://academic.oup.com/imrn/article-pdf/2015/10/2678/1895225/rnu012.pdf#page=12) | [`proposition33_error` and `proposition33_incompatible`](Maass.lean#L1268) | The entire second sum fails the exponential bound for unrestricted $X>0$, with either choice of signs. Both printed equalities cannot hold together for any nonzero $c_2$. |
| [(40), p. 2691](https://academic.oup.com/imrn/article-pdf/2015/10/2678/1895225/rnu012.pdf#page=14) | [`denominator_zero`](Maass/Typo.lean#L9) | At $k=1,T=3$ the middle fraction has a zero denominator while the sine ratio is 2. This appears to be a sign typo. |
| [(43), p. 2691](https://academic.oup.com/imrn/article-pdf/2015/10/2678/1895225/rnu012.pdf#page=14) | [`equation312_false`](Maass.lean#L1301) | The real parts after pairing positive and negative orders have incompatible first derivatives at zero. For all sufficiently large odd $T$ the identity fails somewhere in $0<X\le T$. |
| [(47), p. 2692](https://academic.oup.com/imrn/article-pdf/2015/10/2678/1895225/rnu012.pdf#page=15) | [`taylor_fails`](Maass.lean#L1203) | Neither omission of a factorial can be absorbed in the fourth-order remainder. |
| [Theorem 2.3, (26), p. 2687](https://academic.oup.com/imrn/article-pdf/2015/10/2678/1895225/rnu012.pdf#page=10) | [`constant_admitted`](Maass.lean#L1098) | The stated strip bound admits the constant function 1. Its diagonal integrand is nonintegrable. |
| [(72), p. 2698](https://academic.oup.com/imrn/article-pdf/2015/10/2678/1895225/rnu012.pdf#page=21) | [`split_fails`](Maass.lean#L1157) | Arbitrarily large odd $T$ admit primes in the last range with $4\pi\sqrt p>T$. This breaks the application of Proposition 3.1. |

[Proof notes](NOTES.md) explain the mathematics, the precise formulations and the limits of the conclusions. The [current argument](THEOREM12.md#3-the-continuous-prime-sum) bounds the Eisenstein prime sum directly. A missing argument does not by itself imply a false statement.

## Other files

* [Maass.lean](Maass.lean) contains the Fourier construction, sums, residue computation, Laplace transform and checks of the other steps.
* [Maass/Bessel.lean](Maass/Bessel.lean) gives a self-contained test of the imaginary-order formula starting from the defining series.
* [Manuscript](review/Alpoge.pdf) and [LuaLaTeX source](review/Alpoge.tex). The proof of the averaged Eisenstein estimate uses the short Möbius sum.
* [Alignment report](review/ALIGNMENT.md) and [Span ledger](review/Alpoge.lea) connect the mathematical statements to the compiled project.
* [Numerical checks](review/check.py) reproduce the examples in [checks.txt](review/checks.txt), including the Figure 1 normalization. The [hashes](review/source-sha256.txt) identify the papers examined.

See [the manuscript build instructions](review/README.md) for the PDF, Span and Dragon’s Teeth checks.
