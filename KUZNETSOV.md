# Kuznetsov on the modular surface

[Maass.Kuz.levelOne_kuznetsov](Maass/Unconditional.lean#L18) proves the [prime-power trace identity](Maass/TracePowers.lean#L481) unconditionally on a single level-one cusp basis. For each admissible window with $M\ge 1$ and all sufficiently large real $T$, the formula holds simultaneously at indices $(1,p^j)$ for every prime $p$ and every $j\ge0$. The case $j=0$ gives the diagonal. This is the version used in the [harmonic density theorem](THEOREM12.md).

[Hyperbolic.basis](Maass/GaussianSeparation.lean#L108) constructs the [geometric basis](Maass/BasisDensity.lean#L16) on the modular surface using [Gaussian operators](#the-gaussian-operators-on-the-modular-surface). [ModeBasis.trace_formula](Maass/BasisDensity.lean#L81) derives the hypotheses of [first_kuznetsov](Maass/FirstMode.lean#L56), including [discreteness](THEOREM12.md#discreteness-from-the-modes). The geometric expansion, all three window identities and both [incomplete Eisenstein pairings](#incomplete-eisenstein-pairings) enter that proof. The same basis gives the [Mellin transforms and their zeros](THEOREM12.md#zero-counts-and-contours).

## Recovering the positive Fourier coefficients

For $n>0$, [HeckeModes](Maass/HeckeModes.lean) defines the triangular sum

$$
 (T_n W)(x+iy)=\frac1{\sqrt n}\sum_{ad=n}\sum_{b=0}^{d-1}
 W\left(\frac{ax+b+iay}{d}\right).
$$

Write $c_m(W,y)=\int_0^1 e(mx)\overline{W(x+iy)}\,dx$. [HeckeRows](Maass/HeckeRows.lean) uses adjacent intervals for the sum on $b$ and translation by $1/a$ to eliminate the terms with $a\nmid m$. For every $m\ge 0$ the result is

$$
 c_m(T_n W,y)=\frac1{\sqrt n}\sum_{\substack{ad=n\\ a\mid m}}
 d\,c_{dm/a}(W,ay/d).
$$

It follows that the zero mode stays zero. At $m=1$ only $(a,d)=(1,n)$ contributes. Thus $T_nW=\overline{g(n)}W$ implies $\sqrt n\, c_n(W,y)=g(n)c_1(W,ny)$. This recovers the positive modes needed to unfold the Poincaré series in [firstResolution](Maass/FirstMode.lean#L44). For continuous automorphic representatives, the [pointwise eigenrelations](Maass/HeckeAction.lean) now follow from the corresponding Hilbert space eigenrelations.

## The Hecke operators on the quotient

For $n>0$, let $P_n$ consist of triples $(a,b,d)$ with $ad=n$ and $0\le b<d$. [Integer reduction](Maass/HeckeCosets.lean) gives a unique upper triangular matrix $A_p$ in each left orbit of integral matrices of determinant $n$. Right multiplication by a modular matrix permutes the orbits. This proves that the finite sum takes continuous automorphic waves to continuous automorphic waves.

For $z$ inside the open fundamental domain $D$, count the pairs $(z,\gamma A_p z)$ whose second point also lies in $D$. For each $p$, almost every $z$ contributes twice because the matrices $\gamma$ and $-\gamma$ induce the same map. [Taking adjugates](Maass/HeckeDual.lean) reverses the pairs and preserves hyperbolic area. After division by $2|P_n|$, [both marginals](Maass/HeckeMeasure.lean) equal quotient area. If $U,V$ are the two isometric pullbacks, the [bounded symmetric operator](Maass/HeckeBounded.lean) is

$$
T_n=\frac{|P_n|}{\sqrt n} U^* V .
$$

[Integration for each triangular representative](Maass/HeckeRepresentatives.lean) gives the stated finite sum almost everywhere. Each summand is square integrable whenever the wave is. The constant-mode calculation shows that projection to the cusp space leaves the result unchanged on continuous cusp representatives. For a prime $p$, applying $T_p$ to $T_n$ sends an upper left entry $a$ through two cases. If $p\nmid a$, multiplication by $a$ permutes the $p$ residue classes. If $p\mid a$, the $p$ translates agree by periodicity. [Summing the rows](Maass/HeckeRowProduct.lean) gives the [normalized recurrence](Maass/HeckeComposition.lean)

$$
T_p T_n W=T_{pn}W+\mathbf{1}_{p\mid n} T_{n/p}W .
$$

[Strong induction](Maass/HeckeCommutation.lean) now proves commutation on cusp vectors with continuous representatives. Reversing each finite row proves commutation with reflection there as well.

[Joint.Smoothing.full](Maass/JointSmoothing.lean) adjoins these operators and reflection to a commuting symmetric family of smoothing operators. This step assumes that the smoothing operators commute with each Hecke operator and reflection, and that a sequence of compact members has continuous automorphic representatives in its ranges and trivial common kernel. To compare two operator products on any vector, first apply the compact members. The equalities on continuous waves and the common kernel condition then imply equality on the whole cusp space. Each nonzero joint eigenvector has nonzero eigenvalue for some compact member and therefore has a continuous representative. The next reduction replaces the Bessel mode hypothesis by a differential equation at frequency one.

## The spectral parameter and the first mode

Write $y=e^u$ and $F_k(u)=e^{-u/2}\int_0^1 W(e^u,x)e(-kx)\,dx$. The [differential equation reduction](Maass/ModeRescaling.lean) uses a smoothing family as above and, for each simultaneous eigenspace of the smoothing operators, a common real $q$ such that

$$
F_1''(u)=\big((2\pi e^u)^2+q\big)F_1(u),\qquad
\lim_{u\to\infty}F_1(u)=0.
$$

There is no sign assumption on $q$. For $n>0$, the first mode of $T_n W$ at $u+\log n$ equals $F_n(u)$. The first equation therefore holds for $F_n$ with $2\pi n$ in place of $2\pi$. Reflection gives $F_{-n}$ with the same coefficient, since both operations preserve the joint eigenspace.

**Excluding exceptional parameters.** Suppose $q\ge0$. The [maximum principle](Maass/BesselComparison.lean) compares each mode with a multiple of $\exp(-2\pi |k|e^u)$. For a complex solution it suffices to take its real inner product with its value at the upper endpoint. This gives

$$
|\widehat W_k(y)| \le \sqrt2\,e^{-\pi |k| y} |\widehat W_k(y/2)|,\qquad k\ne0,
$$

where $\widehat W_k(y)=\sqrt y\,F_k(\log y)$. At $y\ge1/2$, the sum of the bounds over both signs is at most $2(10/7)\sum_{k\ge1}4^{-k}=20/21$ times the horizontal supremum at $y/2$. Cuspidality removes the zero coefficient. [Fourier inversion and modular reduction](Maass/CuspContraction.lean) first give boundedness by starting on $1/4\le y\le1/2$. Every orbit meets $y\ge1/2$, so the global supremum is at most $20/21$ times itself. The wave must vanish. Thus a nonzero vector satisfying the equations has $q<0$ and $\lambda=1/4-q>1/4$.

**Identifying the solution.** Put $t=\sqrt{-q}$. [Two differentiations under the integral](Maass/BesselDerivatives.lean) and [integration by parts](Maass/BesselEquation.lean) show that $K_{it}(2\pi e^u)$ solves the same equation and decays. Its Mellin transform rules out identical vanishing. [Uniqueness](Maass/BesselUniqueness.lean) follows by matching values sufficiently far to the right, where the potential is positive. The maximum principle gives equality on that half-line, and uniqueness for a linear system gives equality everywhere. This proves the required first-mode formula up to the scalar coefficient.

## From the radial integral to the differential equation

It suffices to construct the smoothing family $S_v$ for $v\in\mathbb R$ and prove one [integral identity](Maass/RadialEnergy.lean) on its simultaneous eigenvectors. If $S_v W=\chi(v)W$ for every $v$, write $F=F_1$. The identity is

$$
\int_{\mathbb R} P(u,v,w)F(w)\,dw=\chi(v)F(u),\quad
P(u,v,w)=\exp\left[-\pi\left(e^{u+v-w}+e^{u+w-v}+e^{v+w-u}\right)\right].
$$

Lean derives the convergence needed here from square integrability on the modular surface. [Tiling the strip](Maass/RadialEnergy.lean) bounds the integral of $\int_0^1 |W(y,x)|^2\,dx$ against $dy/(1+y^2)$. Bessel's inequality then gives integrability of $|F(w)|$ against $\exp[-d(e^w+e^{-w})]$ for every $d>0$.

Let $L_u=\partial_u^2-(2\pi e^u)^2$. The [symmetric kernel](Maass/RadialWeight.lean) satisfies $L_uP=L_vP$. [Differentiation under the integral](Maass/RadialIntegral.lean) transfers that equality to the transform. Choose $v$ with $\chi(v)\ne0$ by separation. The integral gives decay of $F$ at positive infinity. Symmetry in $u,v$ then gives the [same equation](Maass/RadialEquation.lean) $L_uF=qF$ throughout the eigenspace, with $q=\operatorname{Re}(L_v\chi(v)/\chi(v))$. The case $F=0$ also satisfies this equation.

The kernel for $S_v$ on the upper half-plane is $\sqrt{a}\exp[-\pi a(y/z+z/y+x^2/(yz))]$, where $a=e^v$, $y=e^u$, $z=e^w$ and $x$ is horizontal displacement. Its [horizontal Fourier integral](Maass/RadialGaussian.lean) at frequency one is $\sqrt y\sqrt z\, P(u,v,w)$. For $G_a(y,z,x)$ equal to this Gaussian, define

$$
(C_v W)(u,b) = \int_{\mathbb R^2} G_{e^v}(e^u,e^w,x)W(e^w,b+x)\,e^{-w}\,dw\,dx.
$$

Here $e^{-w}\,dw\,dx$ is hyperbolic area. The [absolute convergence estimate](Maass/RadialCoefficient.lean) integrates also over $0<b\le 1$. Periodicity bounds the integral of $|W(e^w,b+x)|$ over $b$ by one plus the horizontal mean square, independently of $x$. Integrating the Gaussian over $x$ leaves the weight controlled by the strip estimate. Fubini now applies. At frequency one, translation contributes $e(x)$, so [the coefficient of the convolution](Maass/RadialConvolution.lean) is $\sqrt y\int P(u,v,w)F(w)\,dw$.

[Joint.Smoothing.of_gaussian](Maass/RadialConvolution.lean) constructs a mode basis given a [smoothing family](Maass/JointSmoothing.lean) acting by $C_v$ on continuous cusp waves. The next step removes the compactness hypothesis.

## Compactness in the cusp

Let $A$ be a bounded symmetric operator on the cusp space with continuous automorphic representatives in its range. Suppose that $A$ acts by the Gaussian convolution at one fixed scale on continuous cusp waves.

**Horizontal cancellation.** For a periodic $f$ with period one and mean zero, and an even nonnegative $k$ decreasing on the positive half-line, Lean proves

$$
\left|\int_{\mathbb R} k(x) f(x)\,dx\right|
\le 2k(0)\int_0^1 |f(x)|\,dx
$$

when $kf$ is integrable. On $[n,n+1]$ for nonnegative $n$, [subtract the constant](Maass/PeriodCancellation.lean) $k(n+1)$ from $k(x)$. The bound on this interval costs $k(n)-k(n+1)$ times the integral of $|f|$ over a period. Both half-lines telescope. For the Gaussian this removes the growing horizontal width of the kernel high in the cusp.

**Uniform evaluation bound.** For $y\ge 1/2$ and $z>0$,

$$
 e^{-\pi a(y/z+z/y)}(1+z^2)\le
 \left(1+\frac{8}{(\pi a)^2}\right)z^2.
$$

The [strip estimate](Maass/CuspAverage.lean) now bounds the smoothed wave uniformly on this region in terms of the scale and the input norm. This applies to $A^2$ on the entire unit ball because $A$ already gives a continuous wave. The estimate holds at every point by continuity and periodicity.

**Passing to compact operators.** Point evaluation of $A^2$ on continuous representatives gives a bounded linear functional at each point of the fundamental domain. [Bessel's inequality and integration](Maass/SquareCompact.lean) bound the sum of $\|A^2b_i\|^2$ over any finite subset of a Hilbert basis. Truncations therefore converge to $A^2$ in operator norm. Finally $\|A(x-y)\|^2\le \|A^2(x-y)\|\,\|x-y\|$ transfers finite covers of the image of the unit ball to the image under $A$. Thus [$A$ is compact](Maass/GaussianCompact.lean).

## Commutation of the Gaussian operators

[Joint.RadialFamily.basis](Maass/GaussianCommutation.lean) derives all the commutation relations from symmetry, the specified action on continuous cusp waves, and a separating sequence with continuous output.

**Affine maps.** The map $(y,x)\mapsto (|c|y,cx+b)$ for $c\ne 0$ preserves the Gaussian kernel. In the integral it takes $(w,d)$ to $(w+\log|c|,cd)$. The [Jacobian](Maass/GaussianAffine.lean) cancels the change in the hyperbolic density. The case $c=-1$, $b=0$ gives reflection. Summing over the triangular representatives gives the Hecke relation. To extend commutation from continuous cusp waves to arbitrary vectors, [test the difference](Maass/GaussianOperators.lean) against the ranges of the separating sequence. Symmetry moves both operators onto the continuous test vector.

**Changing scales.** At frequency one the two successive kernels have product

$$
P(t,u,s)P(s,v,r)=\exp[-\pi(Ae^{-s}+Be^s)],
$$

where $A=e^{t+u}+e^{v+r}$ and $B=e^{t-u}+e^{u-t}+e^{v-r}+e^{r-v}$. Interchanging $u$ and $v$ leaves $AB$ unchanged. Thus the two products differ by a translation in $s$. The [absolute convergence proof](Maass/RadialCompose.lean) uses the weighted strip estimate to justify exchanging the two integrations. The Hecke relation then transfers equality to all positive modes, reflection gives the negative modes and cuspidality gives zero. [Fourier uniqueness](Maass/GaussianCommutation.lean) and the same symmetry argument give commutation on the entire space.

## The Gaussian operators on the modular surface

Let $D$ be the open fundamental domain, $dA$ hyperbolic area, and $\pi_D$ the projection to quotient coordinates. For $z,w\in\mathbb H$ put

$$
K_u(z,w)=\sqrt{e^u}\exp[-2\pi e^u\cosh d(z,w)],\qquad
m_u=\int_{\mathbb H} K_u(z,w)\,dA(w).
$$

The [mass](Maass/UpperGaussian.lean) is positive, finite and independent of $z$. On $D\times\mathbb H$ use the measure with density $K_u/m_u$ against product area. Project both points to the quotient. [Unfolding](Maass/AutomorphicLift.lean#L185) exchanges the two points, with the two signs of each matrix accounted for. The [projected measure](Maass/GaussianLaw.lean#L61) is symmetric and has quotient area as each marginal. Pulling back along either coordinate gives an isometry on $L^2$. The adjoint of the first composed with the second, multiplied by $m_u$, gives a bounded symmetric operator $S_u$.

**Regularity.** For an input $v$ let $\widetilde v$ be its invariant lift. Testing against [arbitrary vectors and then indicators](Maass/GaussianAction.lean#L62) identifies the output almost everywhere with
$$
(S_u v)(z)=\int_{\mathbb H} K_u(z,w)\widetilde v(w)\,dA(w).
$$
Near any $z$ a constant times a wider Gaussian at scale $u-2$, centred at a nearby point of absolute convergence, dominates the integrand after multiplication by $|\widetilde v(w)|$. Thus the integral converges everywhere and is [continuous](Maass/GaussianRegular.lean#L66). [Logarithmic coordinates](Maass/LogArea.lean) give exactly the [convolution used above](Maass/GaussianRegular.lean#L119).

**Cusp preservation.** If $v$ belongs to the cusp space, unfold its inner product against every compactly supported height test. Only finitely many translates contribute on $D$, uniformly for each test. The fundamental lemma of the calculus of variations gives
$$
\int_0^1 \widetilde v(x+iy)\,dx=0
$$
for [almost every positive height](Maass/CuspLift.lean#L141). Centre the integration variable horizontally at $x$ in the Gaussian integral. The kernel then has no $x$ dependence. The integral of the absolute value is continuous in the centre and bounded on each compact period, so Fubini applies. Periodicity leaves the displayed average unchanged by the horizontal displacement. The smoothed output therefore has [zero constant coefficient at every height](Maass/GaussianCusp.lean#L112).

**Separation.** Take $u_n=\log(n+1)$. The ratio $K_{u_n}/K_0$ at distance $d$ is $\sqrt{n+1}\exp(-2\pi n\cosh d)$. For $r>0$, its maximum outside the ball of radius $r$ divided by its lower bound on the ball of radius $r/2$ tends to zero. The smaller ball has positive $K_0$ mass, so the normalized operators $S_{u_n}/m_{u_n}$ [concentrate at the centre](Maass/GaussianConcentration.lean#L120). On a bounded continuous test in quotient coordinates they converge pointwise inside $D$ and are bounded by the supremum norm. [Dominated convergence](Maass/GaussianSeparation.lean#L52) gives convergence against every $L^2$ vector. Symmetry shows that a vector killed by every $S_{u_n}$ is orthogonal to all these tests. Their density gives [trivial common kernel](Maass/GaussianSeparation.lean#L80), also after restriction to the cusp space.

These properties supply [all fields of the Gaussian family](Maass/GaussianSeparation.lean#L99), giving the simultaneous basis used in the trace and density theorems.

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

## The level-one cusp space

For a continuous $F$ supported on a compact subinterval of $(0,\infty)$, define the incomplete Eisenstein series

$$
E_F(z)=\sum_{\gamma\in\Gamma_\infty\backslash\Gamma} F(\mathrm{Im}(\gamma z)).
$$

[Incomplete](Maass/Incomplete.lean#L58) proves a uniform finite bound on the set of contributing cosets over the fundamental region. It constructs $E_F$ as a bounded-height $L^2$ vector. For each continuous automorphic wave $W$, [unfolding](Maass/Incomplete.lean#L135) gives

$$
\int_X E_F(z)\overline{W(z)}\,d\mu(z)
 =\int_0^\infty F(y)\left(\int_0^1 \overline{W(x+iy)}\,dx\right)\frac{dy}{y^2}.
$$

Define $H$ as the orthogonal complement of the span of the $E_F$. [The cusp criterion](Maass/Incomplete.lean#L232) proves both directions for continuous automorphic representatives of $L^2$ vectors. In the reverse direction, smooth compactly supported tests show that the constant mode vanishes almost everywhere. Continuity promotes this to every positive height.

[OddCusp](Maass/OddCusp.lean#L84) proves that reflection $x+iy\mapsto -x+iy$ preserves area and leaves every $E_F$ fixed, by reindexing the cosets. Hence all odd vectors belong to $H$. For $n\ge0$, take the indicator of $n+2<y<n+3$, $0<x<1/2$ and subtract its reflection. The bands have positive area and are disjoint. This gives an [infinite orthogonal family](Maass/OddCusp.lean#L204) in $H$. The argument concerns the dimension of the space and gives no eigenvalue estimates.

## Incomplete Eisenstein pairings

Let $E_F$ denote the incomplete Eisenstein series obtained by summing $F(\mathrm{Im}(\gamma z))$ over the same cosets as $P_n$. [Local finiteness](Maass/IncompleteWave.lean) makes it a continuous automorphic function. Write

$$
 f(x)=\sqrt{2\pi}\,e^{-\pi x}F(e^{2\pi x}),\quad
 h_F(t)=\widehat f(t),\quad r_F=\sqrt6\int_{\mathbb R}e^{-\pi x}f(x)\,dx.
$$

The Fourier sign is negative. [MellinPackets](Maass/MellinPackets.lean) identifies $r_F$ with the inner product of $E_F$ against the normalized constant. Define $S$ by

$$
 (Sh)(t)=\frac{\Lambda(1+2it)}{\Lambda(1-2it)}h(-t)
$$

away from $t=0$, where $\Lambda$ denotes completed zeta. [Scattering](Maass/Scattering.lean) proves that $S$ is a unitary involution. The value at the single point $0$ is immaterial.

### Two pairings and their status

1. **Proved.** [incomplete_gram](Maass/ConstantTransform.lean#L126) establishes for all compact height tests $F,G$ that
   $$\langle E_F,E_G\rangle=\langle h_F,(1+S)h_G\rangle+\overline{r_F}r_G.$$
2. **Proved.** [prime_pairings](Maass/MixedIdentity.lean#L125) establishes for $G$ smooth in log height, $F$ a compact height test and $n=p^j$ including $j=0$, that
   $$\langle E_G,P_nF\rangle=\sqrt2\int_{\mathbb R}\overline{h_G(t)}\,A(t)D_n(t)H_n(F,t)\,dt$$
   with absolute integrability. Here $A(t)=\overline{1/(\sqrt{\pi}\Lambda(1+2it))}$, $D_n(t)=n^{it}\sum_{d\mid n}d^{-2it}$ and $H_n$ is [modeIntegral](Maass/Whittaker.lean#L22).

### How the pairings suffice

The first identity says the families $E_F$ and $((1+S)h_F/\sqrt2,r_F)$ have identical Gram matrices. [GramProjection](Maass/GramProjection.lean) projects onto the closed span of their pairs. This gives an isometry on the span of the incomplete series and an exact inner-product splitting with its orthogonal complement, the cusp space. The closed span on the transform side consists of the $S$-fixed functions with an arbitrary scalar coordinate.

[WeakMellin](Maass/WeakMellin.lean) distinguishes the two coordinates by translating a smooth test in log height. Translation multiplies the residual coordinate by an exponential and the transform by a character. The Fourier transform of an integrable function is bounded, so the residual term in the difference must vanish. Fourier uniqueness then identifies the other coordinate almost everywhere. [Recovery](Maass/PacketTrace.lean#L60) applies this to the second pairing. In particular the proposed coefficient is square integrable. Combining the splitting with the cusp expansion gives the spectral resolution needed in the trace formula.

### Geometric evaluation of the two left sides

[Unfolding](Maass/IncompleteWave.lean#L141) reduces both inner products to height integrals against the conjugated Fourier coefficients of $E_F$. [RamanujanModes](Maass/RamanujanModes.lean#L153) proves, for $n\ge 0$ and $y>0$,

$$
 \int_0^1 e(nx)\overline{E_F(x+iy)}\,dx
 =\mathbf 1_{n=0}\overline{F(y)}+
 \sum_{c\ge1} R_c(n)\int_{\mathbb R} e(nx)
 \overline{F\left(\frac{y}{c^2(x^2+y^2)}\right)}\,dx .
$$

Only finitely many moduli contribute uniformly on $y\ge b>0$. The Ramanujan sum is $R_c(n)=\sum_{u\bmod c}^{*}e(-nu/c)$. Grouping by the gcd proves $\sum_{d\mid c} R_d(n)=c\,\mathbf 1_{c\mid n}$. [RamanujanSeries](Maass/RamanujanSeries.lean) derives

$$
 \sum_{c\ge1} R_c(n)c^{-w} =
 \begin{cases}
 \zeta(w-1)/\zeta(w), & n=0,\quad\mathrm{Re}\,w>2,\\
 \sum_{d\mid n}d^{1-w}/\zeta(w), & n>0,\quad\mathrm{Re}\,w>1 .
 \end{cases}
$$

### Mellin inversion on the right

[Horizontal](Maass/Horizontal.lean) computes $H(s,a)=\int_{\mathbb R} e(au)(1+u^2)^{-s}\,du$ for $\mathrm{Re}\,s>1/2$. Inserting the gamma integral and integrating a Gaussian gives

$$
 y^{1-s} H(s,ny)=
 \begin{cases}
 y^{1-s}\Gamma_{\mathbb R}(2s-1)/\Gamma_{\mathbb R}(2s), & n=0,\\
 2\sqrt y\,n^{s-1/2} K_{1/2-s}(2\pi ny)/\Gamma_{\mathbb R}(2s), & n>0.
 \end{cases}
$$

For smooth $G$, set $M_G(s)=(2\pi)^{-1}\int_0^\infty G(v)v^{-s}\,dv/v$ and let $D_n^*(w)$ denote the Ramanujan Dirichlet series above. The Lean definition of $M_G$ uses the [equivalent Fourier integral in log height](Maass/HeightInversion.lean). [incomplete_mellin](Maass/EisensteinLine.lean#L122) proves the following identity with $s=\sigma+it$ inside the integral.

$$
 \int_0^1 e(nx)\overline{E_G(x+iy)}\,dx
 = \mathbf 1_{n=0}\overline{G(y)}
 + \overline{\int_{\mathbb R} M_G(s) D_n^*(2s)y^{1-s}H(s,ny)\,dt}.
$$

This holds for every $\sigma>1/2$ when $n>0$ and every $\sigma>1$ when $n=0$. Lean checks the algebra of the normalized factors on the line $\sigma=1/2$ separately.

### Reaching the critical line for positive frequencies

[ReciprocalStrip](Maass/ReciprocalStrip.lean) gives a bound of order $(1+|t|)^{10}$ for $1/\zeta(2s)$, uniform for $1/2\le\sigma\le 1$. The numerator of the Ramanujan series is a finite divisor sum. [HorizontalBound](Maass/HorizontalBound.lean) integrates by parts in $u$ to get $|H(s,a)|\le |s|/a$ for $a>0$ and $\sigma>1/2$. Combining this with [thirteen powers of decay](Maass/HeightDecay.lean) in $M_G$ gives a majorant
$$
 C_{G,n}\frac{1+y}{ny}\frac{1}{1+t^2}.
$$
The derivative estimate uses $1/(1+u^2)$ as a majorant even as $\sigma$ approaches $1/2$.

[CriticalModes](Maass/CriticalModes.lean) proves continuity of the Bessel function in its order at imaginary arguments by dominating the Schläfli integral with a Gaussian. The spectral integrand converges at every $t\ne0$, so dominated convergence gives the positive-frequency formula on the critical line. [MixedIdentity](Maass/MixedIdentity.lean) uses the same bound against the height test and applies Fubini. This proves the mixed pairing, including absolute integrability, without assuming the constant-term identity or any cuspidal input.

### Frequency zero and the constant function

[ScatteringPole](Maass/ScatteringPole.lean) writes $\Lambda(2s-1)/\Lambda(2s)$ in terms of the entire function $w(w-1)\Lambda(w)$. This removes the apparent singularity at $s=1/2$. The only pole in the closed strip $1/2\le\Re s\le3/2$ is at $s=1$, with residue $3/\pi$.

The contour integrand includes $e^{\varepsilon(s-1)^2}$ for $\varepsilon>0$. This equals one at the pole. [ScatteringGrowth](Maass/ScatteringGrowth.lean) and [ZeroEdges](Maass/ZeroEdges.lean) show that the horizontal integrals tend to zero at each fixed $\varepsilon$. Dominated convergence then removes the damping on both vertical lines. With $s=1/2+it$ the result is

$$
 \int_0^1 E_G(x+iy)\,dx
 = G(y)+\int_{\mathbb R}M_G(s)y^{1-s}
   \frac{\Lambda(1-2it)}{\Lambda(1+2it)}\,dt+\sqrt{3/\pi}\,r_G .
$$

[ConstantTransform](Maass/ConstantTransform.lean) identifies the middle term in log-height coordinates with the inverse Fourier transform of $S h_G$. The last term is exactly the normalized constant contribution. [LogPairing](Maass/LogPairing.lean) extends the identity to compact continuous tests by identifying the locally integrable functions that give the two pairings against smooth tests. The extension uses no boundedness assumption on $G\mapsto r_G$ in the log-height $L^2$ norm.

## Building the global isometry

Write $X$ for the quotient, $\iota:H\to L^2(X)$ for an isometric inclusion of the cusp space and $E_t$ for the Eisenstein wave divided by $\sqrt{4\pi}$. A function $v$ has bounded height if it vanishes almost everywhere above some $B$. This allows an arbitrary $L^2$ function below $B$. For these tests, [ScalarParseval](Maass/ScalarParseval.lean#L22) asks for $Qv(t)=\int_X v\,\overline{E_t}\,d\mu$ to belong to $L^2(\mathbb R,dt)$ and for

$$
\|v\|^2 = \|\iota^*v\|^2 + \int_{\mathbb R} |Qv(t)|^2\,dt
  + \left|\sqrt{3/\pi}\int_X v\,d\mu\right|^2 .
$$

[HeightTests](Maass/HeightTests.lean#L55) proves density by cutting off each vector above height $N$ and applying dominated convergence to the squared error. On these tests the integral against every continuous invariant wave exists and is linear, even if the wave has infinite global norm. The proof uses the folded strip $1/2\le y\le B$, $0\le x\le1$. Comparison with the strip up to infinite height proves finiteness of the quotient area and allows the constant coordinate on all of $L^2(X)$.

The norm identity implies $\|Qv\|\le\|v\|$. [Continuous extension](Maass/ScalarParseval.lean#L71) gives $Q$ on the whole space. Density propagates the norm identity and makes $v\mapsto(\iota^*v,Qv,\langle\sqrt{3/\pi},v\rangle)$ a linear isometry. The adjoint recovers the cusp coordinates from representatives of the basis. The Eisenstein integral is used only on bounded-height vectors.

### Fourier coefficients

For a Fourier expansion $\sum_k c_k(y)e(kx)$, the pairing in the trace formula extracts $\overline{c_n(y)}$. [Eisenstein](Maass/Eisenstein.lean#L121) proves this by orthogonality and termwise integration. Lean proves [absolute convergence](Maass/Eisenstein.lean#L190) for polynomially bounded coefficients multiplying $\sqrt y K_{it}(2\pi |k|y)$, since for $n\ge 1$ the integral representation gives

$$
|K_{it}(2\pi n y)|\le e^{-\pi n y}|K_0(\pi y)|.
$$

The [assumed Eisenstein expansion](Maass/Eisenstein.lean#L218) has positive coefficients multiplying $\sqrt y K_{it}(2\pi ny)$ equal to

$$
\frac{n^{it}\sum_{d\mid n}d^{-2it}}{\sqrt{\pi}\,\Lambda(1+2it)},
\qquad \Lambda(s)=\pi^{-s/2}\Gamma(s/2)\zeta(s).
$$

At $n=p^j$, [reversing the divisor index](Maass/Eisenstein.lean#L64) gives the finite wave $\sum_{k=0}^j p^{(2k-j)it}$. [Gamma reflection](Maass/Eisenstein.lean#L55) gives the squared amplitude $\cosh(\pi t)/(\pi|\zeta(1+2it)|^2)$ away from the pole. The hypothesis on the waves is almost everywhere in $t$, so no value at the pole is needed. The constant term drops out at every positive frequency. [Cusp coefficient extraction](Maass/Eisenstein.lean#L244) uses the same bound on both signs of the frequency.

## An alternative via a global isometry

The [constructed analysis map](Maass/ScalarParseval.lean#L99) meets the [Plancherel interface](Maass/Plancherel.lean#L242) used in [the window theorem](Maass/OrbitalWindow.lean#L267). This alternative would require a full spectral representation of the Eisenstein part with a norm identity on bounded-height tests. The unconditional proof uses the two incomplete Eisenstein pairings directly.

## The three local identities

[Transforms](Maass/Archimedean.lean#L270) asks for a pair $G,F$ at each sufficiently large $T$ with

$$
\begin{aligned}
\overline{A_G(t)}A_F(t)&=\frac{w(t/T)}{\cosh(\pi t)},\\
D(G,F)&=\frac{T^2}{\pi^2}\int_\mathbb R v w(v)\tanh(\pi T v)\,dv,\\
B(G,F;r)&=\int_\mathbb R H_T(v)\cos(4\pi\sqrt r\cosh v)\,dv,\qquad r>0,\\
H_T(v)&=\frac{2}{\pi^2}\int_\mathbb R t w(t/T)\tanh(\pi t)\cos(2tv)\,dt.
\end{aligned}
$$

The last line defines $H_T$. Lean proves the first two identities for $G=F$ for every $T\ge1$. The [orbital identity](#the-orbital-identity) holds for all sufficiently large $T$. For comparison of conventions see [Liu–Qi, Appendix A](https://arxiv.org/pdf/1908.06348v2#page=19) and [Streipel, Section 2.1](https://arxiv.org/pdf/2202.01911#page=5).

The [dependency checker](CheckDependencies.lean) follows the compiled proof terms. It checks that the geometric theorems do not depend on spectral assumptions, the local approximation does not use the spectrum, and the final conditional result uses all three parts of the calculation. Logical axioms and mathematical hypotheses are checked separately by inspecting the axiom list and the theorem types.

## A single profile for the window

The assumption on the window gives an entire even function $g$ with $h=g^2$ and with real values on the real axis. Its values on the imaginary axis are real as well. Write $q(v)=\sinh(\pi v)/v$, continued at zero by $q(0)=\pi$. [signed_factor](Maass/WindowFactor.lean#L145) proves that the same $g$ works for every $T>0$. Take

$$
A(t)=\frac{\mathrm{Re}\,g(it/T)}
 {\sqrt{q(t/T)\cosh(\pi t)}}.
$$

The sign inherited from $g$ preserves smoothness through its zeros. Lean proves that $A$ is smooth and even, $A^2=w(t/T)/\cosh(\pi t)$ at every real $t$, and $t\sinh(\pi t)A(t)^2$ is absolutely integrable. Lean also proves

$$
\frac{1}{\pi^2}\int_\mathbb R t\sinh(\pi t) A(t)^2\,dt =
T^2\,\mathrm{diagonal}(w,T).
$$

To choose $G=F$ in the preceding argument, we define the height function by the adjoint integral

$$
\overline{F(y)}=\frac{\sqrt y}{\pi^2}
\int_\mathbb R t\sinh(\pi t) A(t) K_{it}(2\pi y)\,dt,\qquad y>0.
$$

The [inversion conditions](Maass/WindowFactor.lean#L93) require this equation, $A_F=A$, and absolute integrability of the integrand after multiplication by $F(y)/y^2$ on the product of the positive height axis and the spectral line. [InversePair.parseval](Maass/WindowFactor.lean#L100) then proves the height-side diagonal by Fubini. The [separate convergence proof](#absolute-convergence-of-the-inverse-integral) supplies the two-dimensional bound for every profile with the prescribed growth.

[one_profile](Maass/WindowFactor.lean#L165) combines these steps with the orbital identity. In that identity one can use $t\sinh(\pi t)A(t)^2$ in the cosine transform. The theorem returns the precise local input accepted by the density proof.

## Absolute convergence of the inverse integral

[ShiftK](Maass/ShiftK.lean#L140) changes variables in the defining Schläfli integral by $s=\pi y e^u$. The resulting formula is

$$
K_{it}(2\pi y)=\frac12\int_{\mathbb R}
\exp(-2\pi y\cosh u-itu)\,du.
$$

Reflection permits replacing $t$ by $|t|$. The contour moves down by $b$ with $0\le b<\pi/2$. A Gaussian majorant controls the horizontal integrals and the vertical edges. Lean proves

$$
|K_{it}(2\pi y)|\le e^{-b|t|}\,|K_0(2\pi y\cos b)|.
$$

For $T\ge1$ take $d=1/(4T)$ and $b=\pi/2-d$. The decay of $w$ gives $|\sinh(\pi t)A(t)|e^{-b|t|}\ll e^{-d|t|}$. Thus [the inverse integral converges absolutely](Maass/FubiniK.lean#L171) for every $y>0$. Multiplying its integrand by $F(y)/y^2$ and applying the profile bound gives a product majorant proportional to

$$
 |t|e^{-d|t|}\; y^{15/32-1}\,|K_0(2\pi y\cos b)|.
$$

The spectral factor is integrable for each fixed $T$. The height factor has finite integral by [absolute Mellin convergence](Maass/MellinK.lean#L173). This proves the [Fubini estimate](Maass/FubiniK.lean#L124) without assuming any inversion theorem.

## The height estimate

Absolute convergence at each height leaves a separate problem as $y$ tends to zero. Put $p=\pi y$ and

$$
J_p(z)=\int_{\mathbb R} \exp\big(-p(e^u+e^{-u})+(1-iz)u\big)\,du.
$$

[Integration by parts](Maass/KLExpansion.lean) gives
$tK_{it}(2p)=ip(J_p(t)-J_p(-t))/2$. This includes $t=0$. Since $\sinh(\pi t)A(t)$ is odd, the two terms in the inverse integral become equal upon reflection. We can move the contour for $J_p(t)$ in a single direction.

For this shift set $b=\pi/2-1/(8T)$. Translating the $u$ contour and then the real variable by $\log p$ gives the [uniform bound](Maass/KLBound.lean)

$$
 |J_p(t+iv)|\ll_b p^{-(1+v)} e^{-p\cos b-b|t|},
 \qquad -1/2\le v\le0.
$$

The [extension of the amplitude](Maass/KLAmplitude.lean) takes the square roots of $q(z/T)$ and $\cosh(\pi z)$ separately. Both avoid the branch cut for $|\mathrm{Im}\,z|\le31/64$. The product of the amplitude with $J_p$ retains exponential decay $e^{-|t|/(8T)}$. A [second contour shift](Maass/KLDeform.lean#L116) to $v=-31/64$ gives

$$
 |F(y)|\le C_T y^{63/64}e^{-c_Ty},\qquad c_T=\pi\cos b>0.
$$

The moment integrand $|F(y)|/y^{1+31/32}$ is therefore $O_T(y^{-63/64})$ near zero. [KLProfile](Maass/KLProfile.lean#L113) proves the moment condition, both power bounds and continuity after extending $F$ by zero to nonpositive heights.

## Pointwise inversion

Define the Abel integral

$$
 U(x)=\int_0^\infty \overline{F(y)}e^{-2\pi y\cosh x}\,\frac{dy}{y\sqrt y}.
$$

[KLAbel](Maass/KLAbel.lean) proves integrability of $U$, its limit zero at infinity and a formula for its derivative. Differentiation cancels the factor $1/y$. We can then insert the synthesis integral and [exchange the integrations](Maass/KLMixed.lean). The key [Laplace transform](Maass/KLLaplace.lean) is

$$
 2\sinh(\pi t)\sinh x\int_0^\infty K_{it}(2\pi y)e^{-2\pi y\cosh x}\,dy
 =\sin(tx).
$$

To prove it, write $\sinh x/(\cosh u+\cosh x)=\sigma(u+x)-\sigma(u-x)$ with $\sigma(u)=(1+e^{-u})^{-1}$. The [substitution](Maass/KLBeta.lean) $v=\sigma(u)$ turns the Fourier transform of $\sigma'$ into the beta integral with arguments $1-it,1+it$. Gamma reflection and integration by parts give the displayed identity, including the zero cases.

It follows that $U'(x)=-\pi^{-1}\int tA(t)\sin(tx)\,dt$. The cosine transform of $A$ tends to zero by Riemann–Lebesgue, so [the common derivative and limit](Maass/KLForward.lean#L120) give

$$
 U(x)=\frac1\pi\int_{\mathbb R} A(t)\cos(tx)\,dt.
$$

On the other hand, the [Schläfli integral and absolute convergence](Maass/KLForward.lean#L175) give $2A_F(t)=\int e^{-itx}\overline{U(x)}\,dx$. Fourier inversion now [recovers $A_F(t)=A(t)$](Maass/KLForward.lean#L232) for every real $t$. The [spectral product and diagonal](Maass/KLForward.lean#L245) follow without any orbital or spectral hypotheses.

## The orbital identity

[OrbitalWindow](Maass/OrbitalWindow.lean#L233) proves the equality $B(F,F;r)=\int H_T(v)\cos(4\pi\sqrt r\cosh v)\,dv$ for every $r>0$ at sufficiently large $T$. The proof applies the same Gaussian integral to both sides. For $d>0$ write

$$
 \mathcal G_d(B)=\int_{\mathbb R} B(q^2)e^{-dq^2}\,dq,\qquad
 z=\frac{\pi}{d},\qquad C_d=\sqrt{\frac\pi d}\,e^{-2\pi^2/d}.
$$

**The cosine side.** [HeatK](Maass/HeatK.lean) integrates the outer cosine against the Gaussian. Using $2\cosh^2 v=1+\cosh(2v)$ leaves $C_d \exp(-2\pi z\cosh(2v))$. The inner cosine of frequency $2t$ then gives $K_{it}(2\pi z)$ by the Schläfli integral. The result is

$$
 C_d \frac{2}{\pi^2}\int_{\mathbb R} t\sinh(\pi t) A(t)^2 K_{it}(2\pi z)\,dt.
$$

**The geometric side.** In [HeatOrbit](Maass/HeatOrbit.lean), put $r=q^2$, $u=x/y$ and then $v=r/(y(1+u^2))$. The profile estimates give an integrable product bound before the substitutions and the proof tracks absolute integrability through them. The Gaussian integral in $u$ gives the same factor $C_d$. With $J(y)=F(y)/\sqrt y$ the conjugate of the geometric mean becomes

$$
 C_d\int_0^\infty J(y)\int_0^\infty
 \overline{J(v)}\,e^{-\pi v(y/z+z/y)-\pi yz/v}\,\frac{dv}{v}\,\frac{dy}{y}.
$$

[Macdonald’s product formula](Maass/Macdonald.lean#L107) in this normalization is

$$
 \int_0^\infty e^{-\pi v(y/z+z/y)-\pi yz/v}
 K_{it}(2\pi v)\,\frac{dv}{v}
 =2 K_{it}(2\pi y)K_{it}(2\pi z).
$$

Its proof uses two translations in logarithmic coordinates. [MacPair](Maass/MacPair.lean) inserts the inverse integral for $\overline{J(v)}$ and applies this product formula. The remaining height transform is $A_F(t)=A(t)$ by pointwise inversion. This reproduces the cosine-side expression, which is real.

**Recovery at every radius.** The change $r=q^2$ identifies $\mathcal G_d(B)$ with the Laplace transform of $B(r)/\sqrt r$. [Uniqueness](Maass/OrbitalWindow.lean#L138) follows by continuing to the right half-plane and applying Fourier inversion on the vertical line through 1. Both functions are continuous at each positive radius, so the equality applies at every $r=n/c^2$ used in the geometric sum. [window_transforms](Maass/OrbitalWindow.lean#L260) now supplies the full local input for Kuznetsov.
