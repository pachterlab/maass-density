# Provenance of the analytic proofs

The excerpts below are distributed under the [Apache License 2.0](LICENSE-APACHE-2.0). The upstream [zeta23 notice](NOTICE-zeta23) is reproduced verbatim. Each source link names the exact commit used. The local files compile on Lean and Mathlib 4.30.0-rc2. No build of an external project is needed for these excerpts.

## Rectangles and residues

[Maass/Contour.lean](Maass/Contour.lean) brings three sources into the namespace `Maass.Contour`.

* PrimeNumberTheoremAnd contributors, [Rectangle.lean at v4.30.0](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/80c12dfd932e99874e004d65537c57ef6421ff2b/PrimeNumberTheoremAnd/Rectangle.lean). The geometry uses lines 7–9, 30, 35–37, 87–97, 135–141, 155–161, 180–183, 201–219 and 245–251.
* PrimeNumberTheoremAnd contributors, [ResidueCalcOnRectangles.lean at v4.30.0](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/80c12dfd932e99874e004d65537c57ef6421ff2b/PrimeNumberTheoremAnd/ResidueCalcOnRectangles.lean). The integrals and single-pole calculation use lines 9–21, 47–54, 132–135, 169–188, 203–226, 475–592 and 660–677.
* Copyright 2026 Anthropic, PBC. [zeta23, Analytic/RectangleLogDeriv.lean](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/zeta23/Zeta23/Analytic/RectangleLogDeriv.lean), lines 1–18 and 23–386. The finite residue induction and weighted argument principle use the preceding two excerpts.

The port replaces imports, removes blueprint and unused tactic dependencies, isolates helper names, qualifies the real arctangent, simplifies the norm of one and uses the set-difference lemma names of this Mathlib version. The original copyright header precedes the zeta23 portion.

## The logarithmic derivative of gamma

Copyright 2026 Robby Sneiderman. [Maass/Digamma.lean](Maass/Digamma.lean) adapts the imports and lines 51–479 of [PrimeNumberTheoremAnd, DigammaSeries.lean](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/471f10c8164d59ed782680c5cd5d884e632e43c9/PrimeNumberTheoremAnd/Mathlib/Analysis/SpecialFunctions/Gamma/DigammaSeries.lean#L51-L479). It moves the proof to `Maass.Psi`, removes module visibility annotations, adds the finite-dimensional instance import, and adapts two uses of `using!`. The local [uniform estimate](Maass/Digamma.lean#L462) splits the series at the ceiling of the full norm plus one. It retains the logarithmic main term and bounds its complex remainder.

## Analytic methods

The proof of differentiability in [ZeroContour](Maass/ZeroContour.lean#L35) adapts the dominated differentiation argument in [zeta23, WeilEF/VerticalLine.lean](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/zeta23/Zeta23/WeilEF/VerticalLine.lean#L497-L549) to the project's Laplace transform. The proof of analyticity in [GammaLine](Maass/GammaLine.lean#L28) follows [zeta23, GammaFacts.lean](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/zeta23/Zeta23/GammaFacts.lean#L70-L90). Both sources are copyright 2026 Anthropic, PBC. The local Fourier calculation in [EulerLine](Maass/EulerLine.lean#L49) uses the idea of [exponential tilting](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/zeta23/Zeta23/WeilEF/VerticalLine.lean#L43-L83) with the scaling and Fourier convention of this project.

[SOURCES.md](SOURCES.md) records the separately pinned Spectra fork and the other libraries examined.

## The Mellin transform of K

Copyright 2026 Bastiaan J Braams. [Maass/MellinK.lean](Maass/MellinK.lean) adapts lines 48–224 of [lean-DLMF, Bessel/KMellin.lean](https://github.com/bjbraams/lean-DLMF/blob/6f46232bc07d7b645a8a5003a94d2f6ec079dcdf/DLMF/Bessel/KMellin.lean#L48-L224), under the same Apache License 2.0. The definition uses the right-hand side of [Bessel/KIntegralRep.lean, lines 258–260](https://github.com/bjbraams/lean-DLMF/blob/6f46232bc07d7b645a8a5003a94d2f6ec079dcdf/DLMF/Bessel/KIntegralRep.lean#L258-L260) for positive real arguments. The port replaces the upstream imports and annotations, changes the namespace, adjusts the integrability hypothesis and rewrites, and proves the power-of-a-quotient step from the product rule for positive real bases.

This port proves the transform for Schläfli's integral. The upstream equivalence with a separately defined Bessel function and the upstream vertical integrability result are outside its scope. The parity scaling, integration of the full series and [transfer to the density theorem](Maass/MellinCompletion.lean) are local proofs.
