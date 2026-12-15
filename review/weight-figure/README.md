# A replacement for Alpöge and Miller’s Figure 1

The [standalone figure](weight.pdf) is a vector PDF. The [PNG](weight.png) is rendered at 300 dpi. The graph itself is 6.05 inches wide including the labels. All quantities are dimensionless.

## Reading the panels

Panel A plots the admissible replacement for the same T = 101 and the same range of r as [Figure 1 on p. 2683 of the IMRN article](https://academic.oup.com/imrn/article-pdf/2015/10/2678/1895225/rnu012.pdf#page=6). The choice of a unit integral fixes the scale of the bump. No vertical multiplier is applied. This is the fourth-power construction of Proposition 7.3 in the review with the explicit bump used in its numerical checks. Lean uses an abstract normalized smooth bump. The numerical values in this figure come from quadrature.

Panel B tests a different property, the sign of the original auxiliary function on **real** arguments. The shaded portion is below zero, precluding a real square root. This does not indicate negative values in the plotted spectral weight, which uses imaginary arguments. The factor of 10 to the power 43 is printed on the vertical axis. The CSV has the unscaled values. The two highlighted points mark the peak in A and the evaluation at 180 in B.

The [arXiv v2 TeX source](https://arxiv.org/src/1301.5702v2) includes commented plotting code with the factor of 10 to the power 46. It calls FourierTransform with [Mathematica’s default convention](https://reference.wolfram.com/language/ref/FourierTransform.html). The standalone caption and item 5 of Section 7.2.1 in the [manuscript](../Alpoge.pdf#page=21) report the two evaluations at r = 290. The manuscript uses the same plots with a shorter caption.

## Reproduction

Run these commands in this directory with Python 3, mpmath 1.3.0, LuaLaTeX from TeX Live 2026, TeX Gyre Pagella, TikZ and Poppler. The bundled curves.tex suffices for a typesetting-only rebuild.

    python3 curves.py > values.txt
    latexmk -lualatex -interaction=nonstopmode -halt-on-error weight.tex
    pdftoppm -png -r 300 -singlefile weight.pdf weight

The program generates spectral.csv, real.csv and curves.tex. It evaluates both integrals at 76 decimal digits of working precision. It doubles the quadrature mesh from 320 to 640 nodes, checks selected evaluations by independent adaptive quadrature and reproduces the exact negative derivative test for the original bump. See [values.txt](values.txt) for numerical checks. The sample locations of the maximum and zero crossings are numerical estimates.

## Figure and document checks

Dragon’s Teeth reported zero errors and zero warnings in its figure source and palette checks. Blue indicates the replacement, charcoal the original function and orange its negative values. The shaded area, zero line and labels preserve the distinction in grayscale. The type matches the manuscript. The text is legible at native size, the figure has descriptive alt text, and the PDF reading order is the figure followed by its caption. The two links point to the original paper and its source code. No table or running headers are used.

The math checks found MathML for all 21 caption formulas and no overfull boxes. The TeX log lists partial tagging compatibility for amsmath, amsbsy, tikz, pgfrcs and hyperref, and unknown status for pgf and pgfcore. The figure tag and its bounds were checked in the PDF structure. Full PDF/UA validation was unavailable because veraPDF was absent.

The shared figure_style.json comes from Pachter Lab’s Dragon’s Teeth, under the included BSD license. The graph uses the manuscript’s Pagella font family.
