# Paper and Lean correspondence

[Harmonic one-level density for Maass forms of level one](Alpoge.pdf) · [Source](Alpoge.tex) · [Span ledger](Alpoge.lea) · [Lean output](lean-types.txt) · [Reproduction](README.md)

This report concerns the ten numbered mathematical statements. The [formal density result](../Maass/Unconditional.lean#L28) uses the harmonic weight in equation (1.2). The unweighted interpretation remains open in this project. The comparison below applies to the revised manuscript. It does not transfer to the original wording of Alpöge and Miller.

## Verification record

* **Alignment** — PASS for all ten rows. Span 0.2.0 found ten coherent entries, no missing side and no conflicting entry. The statement order check accepted two forward declarations. The source check resolved the 226 indexed declarations in the seven selected files. Dragon’s Teeth checked the selected mappings file by file. Span treats theorem, proposition and lemma as compatible statement kinds. It reported six such differences. The IMRN revision leaves all ten statements, the proof diagram and both plotted functions unchanged. The caption of Figure 2 now links to the published Figure 1.
* **Proof** — PASS for all ten rows. In the proof check preceding the prose edit, Dragon’s Teeth compiled each of the seven source files and checked the transitive axiom list for each selected declaration. The Lake build completed with 8,474 jobs. The [project dependency check](../CheckDependencies.lean) reported 182 passes. Each of the ten [compiled signatures](lean-types.txt) has exactly the transitive axiom list `propext`, `Classical.choice`, `Quot.sound`. No assumption of RH or GRH occurs in the final statement.
* **Correspondence** — MATCH (FAITHFUL) for each row under the conventions and scope identified below. These are mathematical judgments by Codex, the same assistant that revised the paper. There was no independent reviewer. Neither compilation nor Span decides equivalence between mathematical prose and Lean. The historical assessment, the discussion of priority, the numerical plots in Figure 2 and the analysis of Alpöge and Miller’s Figure 1 and the second Bessel argument at large argument are outside these ten statements.

The PDF links use revision `ce1c641c34ce6425e609a6d41093ede483c0dfcd` of the private repository. The relative paths below refer to the corresponding local sources. The page and line numbers identify the statements even in readers that ignore link fragments.

| Result | Manuscript | Declaration | Lean source |
|---|---|---|---|
| [1.1](Alpoge.pdf#page=4) | [`thm:density`](Alpoge.tex#L294) | `Maass.Kuz.harmonic_one_level_density` | [Density, 28](../Maass/Unconditional.lean#L28) |
| [2.1](Alpoge.pdf#page=6) | [`thm:trace`](Alpoge.tex#L434) | `Maass.Kuz.levelOne_kuznetsov` | [Kuznetsov, 18](../Maass/Unconditional.lean#L18) |
| [3.1](Alpoge.pdf#page=7) | [`lem:moduli`](Alpoge.tex#L519) | `Maass.Kloosterman.bound` | [Kloosterman, 329](../Maass/Kloosterman.lean#L329) |
| [3.2](Alpoge.pdf#page=9) | [`lem:osc`](Alpoge.tex#L621) | `Maass.Density.oscillatory_bound` | [Kernel, 255](../Maass/Kernel.lean#L255) |
| [4.1](Alpoge.pdf#page=9) | [`prop:primes`](Alpoge.tex#L667) | `Maass.Density.prime_eisenstein` | [PrimeMean, 244](../Maass/PrimeMean.lean#L244) |
| [5.1](Alpoge.pdf#page=11) | [`lem:mertens`](Alpoge.tex#L808) | `Maass.Mertens.weighted` | [Mertens, 275](../Maass/Mertens.lean#L275) |
| [7.1](Alpoge.pdf#page=19) | [`lem:pole`](Alpoge.tex#L1367) | `Maass.clockwise` | [Maass, 589](../Maass.lean#L589) |
| [7.2](Alpoge.pdf#page=19) | [`prop:exp`](Alpoge.tex#L1390) | `Maass.Laplace.no_exp` | [Maass, 877](../Maass.lean#L877) |
| [7.3](Alpoge.pdf#page=20) | [`prop:three`](Alpoge.tex#L1445) | `Maass.lemma36_false` | [Maass, 1257](../Maass.lean#L1257) |
| [7.4](Alpoge.pdf#page=20) | [`prop:bessel`](Alpoge.tex#L1493) | `Maass.Bessel.lemma37_false` | [Bessel, 202](../Maass/Bessel.lean#L202) |

## Mathematical comparison

**1.1. Choice of spectrum and normalization.** A different spectrum for each test, an empty family, fictitious zeros or division by zero would invalidate this comparison. The existential quantifiers over the basis and zeros precede all tests. [ModeBasis](../Maass/BasisDensity.lean#L16) has a Hilbert basis indexed by the natural numbers in the [actual cusp space](../Maass/Incomplete.lean#L187), nonnegative parameters and geometric modes. Its [eigenvectors](../Maass/BasisDensity.lean#L37) have the required Hecke action. [MellinData](../Maass/MellinCompletion.lean#L143) counts zeros by analytic order in each height truncation. The [harmonic weight and average](../Maass/Density.lean#L595) retain the first coefficient and divide by the trace at 1. Eventual nonvanishing is explicit.

The [admissibility conditions](../Maass/Application.lean#L146) include a nonzero square, even entire root real on the real axis, vanishing through degree $2M-1$ and an integrable Fourier preimage on the closed quarter band. The bump in Section 1 supplies nonzero examples. The test is smooth, complex valued and even, with closed support contained in the **open** interval of [radius](../Maass/Theorem12.lean#L248) $2-2/(2M+1)$. With $M\ge4$ the limits hold over real scales and over odd integers. The zero argument uses $2\log T$ and the limit is $F(0)+\phi(0)/2$. The same basis has the trace property from order one.

**2.1. Scope of Kuznetsov.** The [predicate](../Maass/TracePowers.lean#L481) places the scale threshold before both the prime and exponent. Thus the threshold cannot vary with the index. The exponent zero gives the mass. The two indices are exactly $(1,p^j)$. Substitution $t=Tv$ accounts for the factor $T^2$ multiplying the rescaled diagonal. The [cosine transform](../Maass/Theorem12.lean#L51) includes $2/\pi^2$. The [modulus sum](../Maass/Density.lean#L202) starts at 1 and the [continuous term](../Maass/TracePowers.lean#L454) is subtracted. The extraneous zero-list variable fills the spectrum record and the trace ignores it. The statement requires admissibility with $M\ge1$. No general two-index or all-scale formula is claimed.

**3.1. Uniformity in the modulus.** [Normalization](../Maass/Kloosterman.lean#L324) uses units and their inverses, with first index 1, and divides by the modulus exactly once. The branch at modulus zero is excluded by the stated lower bound. The constant precedes both integer arguments. The proof covers composite moduli, modulus 1 and second index zero. The exponent is $-1/8$.

**3.2. Oscillation.** [Moments](../Maass/Kernel.lean#L21) requires absolute integrability and cancellation at every degree from 0 through $2M$, and an integrable weighted absolute moment bounded by a constant times $T^{1-2M}$. The extra weight is $\exp(15|v|/16)$. No oscillatory estimate is assumed. One can test the hypotheses on a fixed smooth compactly supported derivative of order $2M+1$ multiplied by $T^{1-2M}$. Both the bound and the threshold precede every positive real $X$. The complex coercion of the real integral preserves its absolute value.

**4.1. Sum over primes.** [The block](../Maass/Density.lean#L284) at exponent 1 and cutoff parameter $2b$ has the prime weight $\log p/(2\sqrt p\log T)$, test argument $\log p/(2\log T)$ and cutoff $T^{2b}$. [The continuous coefficient](../Maass/TracePowers.lean#L457) agrees at this exponent. The hypothesis allows any globally bounded complex test, including the constant one, and requires $0<b<2$ and an admissible window of order at least one. [BelowMass](../Maass/Density.lean#L17) divides the norm of the sum by $T^2$ and takes its limit. Moving the norm inside the sum or asserting an estimate at each prime would change the result.

**5.1. Logarithm in the weighted limit.** The [weight and location](../Maass/Mertens.lean#L166) in [smoothSum](../Maass/Mertens.lean#L233) use $\log T$, as required after the prime-square substitution. The floor and closed upper endpoint include primes exactly equal to $T^b$. The hypotheses allow any positive real $b$ and complex $C^1$ test. There is no evenness or support condition. Taking the test identically one gives the limiting value $b$, which would detect a factor of two.

**7.1. Residue sign.** The [pole](../Maass.lean#L557) is at $-ikT$ for an odd natural $T$ and a natural $k$. The [integrand](../Maass.lean#L587) contains the external factor $1/T$. For any complex function continuous there, the punctured limit includes the clockwise multiplier $-2\pi i$. The resulting value is $2iT^2k^2F(-ikT)$. Testing $k=0$ gives zero, as it must. The lemma asserts a local limit only.

**7.2. Uniform remainder.** The [integral representation](../Maass.lean#L640) uses twice its natural-number argument as the Bessel order. Consequently [sumJ](../Maass.lean#L788) has orders $2T(k+1)$. The real sequence must be absolutely summable with nonzero first coefficient. A sequence supported at zero qualifies. The zero sequence is excluded. Negating [Small](../Maass.lean#L873) rules out any fixed positive constants and threshold working for all positive $X$ and all sufficiently large odd $T$. A bound restricted to $X\le T$ escapes this counterexample, as the paper explains.

**7.3. A common witness.** [TestWeight](../Maass.lean#L152) encodes the eighth-order zero with positive smooth factor at zero, evenness, nonnegative even smooth square root of band at most $1/16$ and smooth Fourier transform of closed support inside $(-1/4,1/4)$. The formal proof supplies one such weight for all three failures. On odd scales the [integer grid](../Maass.lean#L339) is exactly $|\alpha|<T/2$. [The terms](../Maass.lean#L429) contain the same derivatives and powers of $Y,T$. [Estimate](../Maass.lean#L440) allows a separate constant and threshold for each triple $(2,5,9)$, $(3,5,10)$, $(4,6,11)$ and includes the upper endpoint $Y=T/(2\pi)$. The lower bounds at $Y=1/6$ and $T=12n+1$ suffice to negate all three estimates. The proof in the text also gives an upper bound. The linked conclusion covers only the failures in parts (2)–(4).

**7.4. Uniform Bessel expansion.** The [series](../Maass/Bessel.lean#L16) uses order $it$ with $t=2r$. For positive $x,t$, the [phase](../Maass/Bessel.lean#L106) satisfies $t\xi(x/t)=\sqrt{x^2+t^2}-t\operatorname{arsinh}(t/x)$. The correction and both error terms in [Printed](../Maass/Bessel.lean#L117) use the same powers of this radius as the paper. The negation excludes every complex leading constant and every positive uniform error constant even with a free lower threshold on $t$. The proof takes $x$ down to zero at each fixed large $t$, so it never substitutes the excluded endpoint. The separate $x=r^6$ check is outside this declaration.

## Scope and failure checks

For each pair the reviewer checked (1) vacuity, (2) redundant inputs, (3) trivial specialization, (4) quantifier order, (5) direction or uniqueness, (6) stronger hypotheses or a weaker conclusion, (7) definition drift, (8) type mismatch, (9) extra trusted assumptions, (10) omitted boundaries, (11) restrictions on scope and (12) misleading names. The numbering follows [Dragon’s Teeth](https://github.com/pachterlab/dragons_teeth) and [Span](https://github.com/pachterlab/span). Each entry below records the PRESENT items. All other items for that pair were assessed ABSENT. All restrictions listed under 11 are disclosed in the manuscript.

| Result | Present | Effect on the claim |
|---|---|---|
| 1.1 | 11 | Harmonic average, one common basis, admissible weights and open support interval |
| 2.1 | 2, 11 | Zero lists do not enter the trace. First index 1, second a prime power, large scales |
| 3.1 | 11 | First index 1 and positive modulus |
| 3.2 | 11 | Moment hypotheses, large scales and all positive arguments |
| 4.1 | 11 | Averaged prime term with $0<b<2$ |
| 5.1 | 11 | Positive endpoint and continuously differentiable test |
| 7.1 | 11 | Local limit for positive odd scales |
| 7.2 | 11 | Real absolutely summable sequences with nonzero initial value, unrestricted positive arguments |
| 7.3 | 11 | Existence of one simultaneous counterexample to parts (2)–(4) |
| 7.4 | 11 | Uniform expansion for sufficiently large imaginary order and all positive arguments |

## Document checks

The PDF was rebuilt with LuaLaTeX, Unicode Math, TeX Gyre Pagella and AMS theorem environments. These replace the earlier pdfLaTeX font setup and manually styled headings. Dragon’s Teeth reported no source or math lint errors or warnings, 72 literal displays, 144 checked relations, no overfull boxes and embedded MathML for all 978 formulas. The PDF check verified the author metadata, the link from the byline to its footnote and the two destinations in the footnote. It resolved 198 internal links, including both links for each of the 26 entries in the table of contents, found all ten statement links on their respective pages and checked the targets of the 49 distinct pinned source URLs against local Git objects. [Figure 1](Alpoge.pdf#page=5) links to ten results in the paper and twelve intermediate Lean declarations. Traversing the compiled Lean terms gave 59 reachable pairs. Span reduced these to 19 arrows. [Figure 2](Alpoge.pdf#page=22) has three cross-references and links to the published plot on p. 2683. We checked the page numbers of the Oxford PDF links against the 24-page IMRN article. Both data files and the TikZ curves were regenerated and matched the standalone figure. Remote availability was not tested.

The LaTeX log flags partial tagging compatibility for `amsmath`, `amsbsy`, `tikz`, `pgfrcs` and `hyperref`. The tagging status of `pgf` and `pgfcore` is unknown. The final veraPDF stage could not run because the validator was unavailable. **PDF/UA conformance remains unverified.** The visual and structural review below does not certify conformance.

| Dragon’s Teeth review | Result |
|---|---|
| M1 and R2, images and diagrams | Both figures have alternative text and captions. Figure 1 distinguishes the independent checks. Figure 2 distinguishes the spectral weight from real-axis evaluations and labels the multiplier in B. |
| M2, artifacts | Pass. The repeating page furniture contains no mathematical material. |
| M3, reading order | The single-column text, table, proofs and bibliography follow the document order. The diagram appears on page 5 and the weight plots on page 22, linked from Sections 1 and 7.2.1 respectively. The tag tree groups the floats at the end. |
| M4, headings | Pass. Sections, subsections and subsubsections use consecutive levels. |
| M5, table | Pass. The three column headings and five row labels are tagged as headers. |
| M6, links | Pass in context. Numbered Lean links name their results. Original equation links occur in the corresponding discussion. |
| M7, color | Pass. The graph labels, numerical annotations and shaded region below zero remain meaningful without color. |
| M8, contrast | Pass. Black text and dark blue links on white exceed 4.5 to 1. |
| M9 and M10, metadata | Pass. English language and the manuscript title are set. |
| R1, equations | Pass. All mathematics is typeset. |
| R3, notation | Pass. The Fourier convention, harmonic weights and two kernel notations are explicit. |
| R4, statements | Pass. Theorems, lemmas, propositions and proofs use AMS environments. |

## Source identity

The version details and commands are in [README.md](README.md). Repeat the comparisons after any change to the corresponding statements, definitions or proofs.

| File | SHA-256 |
|---|---|
| [Alpoge.tex](Alpoge.tex) | `cf64e79ff2330550560f8cc07f6a5b77c22f5f49f4291ebd4c112f2f73ccfc3c` |
| [Alpoge.lea](Alpoge.lea) | `2e214ab715250434d8e0887528f9a4e519a9c6ed3c052f54a614424f4f8cbf03` |
