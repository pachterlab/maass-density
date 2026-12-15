# Kuznetsov on the modular surface

[Plancherel.kuznetsov](Maass/Plancherel.lean#L294) derives [PrimePowerKuznetsov](Maass/TracePowers.lean#L481) for an orthonormal discrete spectrum from two inputs. One is the spectral decomposition of the modular surface with the Fourier coefficients of its waves. The other is a pair of height profiles realizing the specified window by three integral identities. **The result is conditional.** The formal proof of the geometric expansion on the standard fundamental region is independent of both inputs.

[KernelModel.from_plancherel](Maass/Plancherel.lean#L316) applies the result in the [density theorem](THEOREM12.md). Its operator model supplies the discreteness conditions and unit norms. The analytic hypotheses for the completed $L$-functions remain separate.

## The geometric calculation

Put $z=x+iy$, $e(x)=\exp(2\pi i x)$, and use $dx\,dy/y^2$ without rescaling the area. For continuous $F$ supported in a compact subinterval of $(0,\infty)$, set

$$
P_n F(z)=\frac1{\sqrt n}\sum_{\gamma\in\Gamma_\infty\backslash\Gamma}
 F(n\,\mathrm{Im}(\gamma z))\,e(n\,\mathrm{Re}(\gamma z)),\qquad n>0.
$$

Here $\Gamma=\mathrm{SL}_2(\mathbb Z)$ and the stabilizer includes the sign. The Lean function `poincare` is the sum before division by $\sqrt n$. [The lift](Maass/Tiling.lean) includes the division. The inner product conjugates the first argument.

1. [Cosets](Maass/Cosets.lean) chooses the identity and matrices with primitive bottom rows $(c,d)$, $c>0$. Each $d$ is the standard representative of a unit modulo $c$ plus $ck$. The top left entry represents its inverse. [ModularLift](Maass/ModularLift.lean) proves that right multiplication permutes these cells up to the stabilizer, so the series is invariant.
2. [Domain](Maass/Domain.lean#L215) proves the tiling for the open region $|z|>1$, $|x|<1/2$. It uses Mathlib's reduction theorem and uniqueness up to sign, proves the boundary null, then sums over all translates to obtain the strip $0<x\le1$. The code stores $(y,x)$ in that order.
3. [Tiling](Maass/Tiling.lean) establishes integrability and unfolds the pairing on this region. [Plancherel](Maass/Plancherel.lean) proves square integrability, vanishing above a finite height, and zero mean for every $P_n F$. It also unfolds against a continuous invariant wave, including waves outside $L^2$.
4. [Unfold](Maass/Unfold.lean#L218) takes the first Fourier coefficient. The identity cell gives the diagonal. For each positive $c$, translation by $k+d_0/c$ changes the period integral into a real-line integral. The two phases give $e((d_0+n d_0^{-1})/c)$. The resulting finite sum over units is exactly the [Kloosterman sum](Maass/Kloosterman.lean#L228) already used by the arithmetic estimates.

Write $r=n/c^2$ and $z'=-r/(x+iy)$. Define

$$
D(G,F)=\int_0^\infty\overline{G(y)}F(y)\frac{dy}{y^2},\quad
B(G,F;r)=\frac1{\sqrt r}\int_0^\infty\frac{\overline{G(y)}}{y^2}
 \int_{\mathbb R} F(\mathrm{Im}\,z')e(\mathrm{Re}\,z'-x)\,dx\,dy.
$$

Combining [vector_pair](Maass/Plancherel.lean) and [geometric](Maass/Orbital.lean#L86) gives

$$
\langle P_1G,P_nF\rangle =
\mathbf 1_{n=1}D(G,F)+\sum_{c\ge1}\frac{S(1,n;c)}{c} B(G,F;n/c^2).
$$

If $F$ vanishes below $a>0$ and $G$ below $b>0$, a nonzero term requires $c^2\le n/(ab)$. This justifies the sum over moduli before approximation.

## Passing to the spectral limit

Use the height transform

$$
A_F(t)=\int_0^\infty F(y)\sqrt y\,K_{it}(2\pi y)\frac{dy}{y^2}.
$$

[Whittaker](Maass/Whittaker.lean) checks the rescaling by $n$, the conversion of the prime-power divisor sum to cosines, and Parseval's identity given the spectral coordinates. With $n=p^j$, the cuspidal term has summand $|a_1(u)|^2\lambda_u(n)\overline{A_G(t_u)}A_F(t_u)$. At $n=1$ we use $\lambda_u(1)=1$. The continuous term is

$$
\int_\mathbb R \frac{\cosh(\pi t)}{\pi |\zeta(1+2it)|^2}
 \overline{A_G(t)} A_F(t)
 \sum_{k=0}^j\cos((2k-j)t\log p)\,dt.
$$

[Archimedean](Maass/Archimedean.lean) extends the calculation to profiles that need not vanish near zero. With $\alpha=31/32$, a profile satisfies $|F(y)|\le C\min(y^\alpha,y^{1-\alpha})$ and $\int_0^\infty |F(y)|y^{-1-\alpha}\,dy<\infty$. The proof constructs continuous cutoffs, proves convergence of $A_F$ using absolute Mellin convergence of $K$, and bounds all mixed truncated orbital integrals by $C' r^{15/32}$. The estimate uses

$$
\mathrm{Im}\,z'=\frac{r/y}{1+(x/y)^2}.
$$

For fixed $n$, the proved bound $|S(1,n;c)|/c\ll c^{-1/8}$ gives a summable majorant $O_n(c^{-17/16})$. [PairLimit.geo](Maass/Kuznetsov.lean) passes through the geometric sum. Mixed inner products at $n=1$ now imply that the vectors are Cauchy. [StrongLimit](Maass/StrongLimit.lean) propagates this to any fixed $p^j$ using the bounded Hecke eigenvalues at that index and the elementary bound $j+1$ on the divisor sum. The proof identifies continuous coordinates by an almost-everywhere convergent subsequence in $L^2$. It requires no Weyl law or assumed interchange with the cuspidal series.

## What remains

**Global spectral theory.** [Plancherel](Maass/Plancherel.lean#L242) asks for a linear isometry from the actual quotient $L^2$ space into the sum of the cusp space, $L^2(\mathbb R,dt)$ and the constant line. The constant coordinate must vanish for mean-zero vectors. The other coordinates must come from integration against continuous invariant waves, with the Eisenstein integral required only on vectors of bounded height. The positive Fourier modes must have the indicated $\sqrt y K_{it}(2\pi ny)$ shape, with Hecke coefficients and the normalized Eisenstein amplitude. Neither the compact operator theorem nor the geometric calculation constructs this isometry or these waves.

**Local analysis.** [Transforms](Maass/Archimedean.lean#L270) asks for a pair $G,F$ at each sufficiently large $T$ with

$$
\begin{aligned}
\overline{A_G(t)}A_F(t)&=\frac{w(t/T)}{\cosh(\pi t)},\\
D(G,F)&=\frac{T^2}{\pi^2}\int_\mathbb R v w(v)\tanh(\pi T v)\,dv,\\
B(G,F;r)&=\int_\mathbb R H_T(v)\cos(4\pi\sqrt r\cosh v)\,dv,\qquad r>0,\\
H_T(v)&=\frac{2}{\pi^2}\int_\mathbb R t w(t/T)\tanh(\pi t)\cos(2tv)\,dt.
\end{aligned}
$$

The last line defines $H_T$. Existence of such profiles, including the required bounds, still needs proof for the paper's windows. These conditions involve no arithmetic moduli, spectral enumeration or automorphic forms. A possible route is Kontorovich–Lebedev inversion followed by the local Bessel transform. For comparison of conventions see [Liu–Qi, Appendix A](https://arxiv.org/pdf/1908.06348v2#page=19) and [Streipel, Section 2.1](https://arxiv.org/pdf/2202.01911#page=5).

The [dependency checker](CheckDependencies.lean) follows the compiled proof terms. It checks that the geometric theorems do not depend on spectral assumptions, the local approximation does not use the spectrum, and the final conditional result uses all three parts of the calculation. Logical axioms and mathematical hypotheses are checked separately by inspecting the axiom list and the theorem types.
