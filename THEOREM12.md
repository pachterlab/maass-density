# The harmonic one-level density

[Maass.Kuz.harmonic_one_level_density](Maass/Unconditional.lean#L28) proves the harmonic formulation of [Alpöge–Miller, IMRN Theorem 1.3, equation (21)](https://academic.oup.com/imrn/article-pdf/2015/10/2678/1895225/rnu012.pdf#page=8). The manuscript defines the harmonic weight on [page 3](review/Alpoge.pdf#page=3) and explains the correction in [Section 7.1.1](review/Alpoge.pdf#page=18). The proof constructs the cusp basis and its zeros, then proves both the [prime-power Kuznetsov identity](Maass/Unconditional.lean#L18) and the density limit for this same spectrum. Neither RH nor GRH is a hypothesis.

## Statement and conventions

Write $F=\widehat\phi$, with $\phi(z)=\int_{\mathbb R} F(v)e^{2\pi ivz}\,dv$. The input is a smooth even $F$ whose closed support lies in $(-r,r)$, where $M\ge4$ and $r=2-2/(2M+1)$. Choose $0<b<r$ with support in $[-b,b]$ and put $L=2\log T$. For a form $u$ with spectral parameter $t_u$ and first Fourier coefficient $a_1(u)$, take

$$
\omega_u=\frac{|a_1(u)|^2}{\cosh(\pi t_u)\|u\|_2^2},\qquad
W(v)=\frac{v\,\mathrm{Re}\,h(iv)}{\sinh(\pi v)},\qquad W(0)=0.
$$

The [window class](Maass/Application.lean) requires $h=g^2\ne 0$ with $g$ entire, even and real on the real axis. The derivatives of $h$ of orders $0$ through $2M-1$ vanish at zero. Also $h$ is the inverse Fourier transform of an integrable function supported in $[-1/4,1/4]$. These are hypotheses on the test data. The theorem constructs a discrete spectrum and enumerates the zeros of its completed Mellin transforms with multiplicity before quantifying over $h,M,F$. It proves that the denominator is eventually nonzero and gives the following limit both for real $T\to\infty$ and along $T=2n+1$.

$$
\frac{\displaystyle\sum_u \omega_u W(t_u/T)
 \sum_{\rho_u}\phi\!\left(\frac{L(\rho_u-1/2)}{2\pi i}\right)}
{\displaystyle\sum_u\omega_u W(t_u/T)}
\longrightarrow F(0)+\frac{\phi(0)}2.
$$

The [statistic](Maass/Density.lean#L610) uses complex arguments. The real parts of both the Maass zeros and the zeta zeros may differ from $1/2$.

## Where the proof stands

[`arithmetic_side`](Maass/TracePowers.lean#L575) needs only the weight and test-function hypotheses. Put $D_T=$ [`rhsMass`](Maass/TracePowers.lean#L564), the proposed right-hand side of Kuznetsov at 1. Let $P_T=$ [`rhsSum`](Maass/TracePowers.lean#L568) be the corresponding prime, prime-square and higher-power sums with the prime-square correction $C_T$ separated off. Lean proves

$$
\frac{D_T}{T^2}\to\frac{1}{\pi^2}\int_{\mathbb R}|v|W(v)\,dv>0,\qquad
\frac{P_T}{D_T}\to0,\qquad
F(0)+C_T-2\frac{P_T}{D_T}\to F(0)+\frac{\phi(0)}2.
$$

The quantities here are given by explicit sums and integrals. This arithmetic result only requires $M\ge1$ and an even $C^1$ function $F$ with support in $[-b,b]$ for $0<b<r$, along with the stated conditions on $h$. Identifying their role in the zero statistic requires spectral theory. [`trace_parts`](Maass/TracePowers.lean#L486) splits the prime-power Kuznetsov identity into the terms needed in [`real_density`](Maass/TracePowers.lean#L373). The Gaussian construction supplies the spectral input. A [second proof](Maass/TracePowers.lean#L356) uses Kuznetsov only at $1,p,p^2$ with additional local hypotheses described in Section 4.

| Step | Lean result |
|---|---|
| [Bounded symmetric operators](Maass/GaussianLaw.lean) | The normalized kernel projects to a symmetric measure on pairs with the quotient area as both marginals. |
| [Continuity](Maass/GaussianRegular.lean) | Every output has a continuous automorphic representative. The coordinate formula agrees with the Gaussian convolution used in the Fourier calculation. |
| [Cusp preservation](Maass/GaussianCusp.lean#L112) | The constant mode vanishes at every height after smoothing a cusp vector. |
| [Separation](Maass/GaussianSeparation.lean#L80) | The only vector killed at every scale $\log(n+1)$ is zero. |

From these properties Lean constructs the [joint eigenbasis](Maass/GaussianCommutation.lean) with the [first Bessel mode](Maass/BoundedModes.lean#L114) and real nonnegative spectral parameters. It then derives the [prime-power trace formula](Maass/FirstMode.lean#L56) and the [analytic data for the explicit formula](Maass/ProfileZeros.lean#L19), including the zero lists.

[Pointwise inversion](Maass/KLForward.lean#L232) proves the spectral product and diagonal. [The orbital identity](KUZNETSOV.md#the-orbital-identity) holds at every positive radius for all sufficiently large scales. The [Kuznetsov theorem for this window](Maass/OrbitalWindow.lean#L267) uses the normalized spectral decomposition and discreteness. [ModeBasis.completion](Maass/BasisDensity.lean) provides the completed $L$-functions used in the density calculation.

### Discreteness from the modes

Given a [ModeBasis](Maass/BasisDensity.lean#L16), the parameter and the first coefficient of each representative are available. The [supremum estimate](Maass/HeckeSup.lean) on the triangular Hecke sum gives $|g(n)|\le n^2$ for $n\ge1$, uniformly over the basis. On the fundamental region the fourth-power decay bound for $K_{it}(2\pi ny)$ now bounds each nonconstant Fourier coefficient by $C|a_1|/n^2$, uniformly in $t$. Integrating the resulting pointwise bound over the quotient gives $1\le C'|a_1|$ for unit vectors.

For every compact height test $F$, the packet inner products tend to zero by orthogonality. Dividing by the first coefficient shows that $\widehat F(t_u)$ tends to zero. The [height transforms](Maass/SpectralEscape.lean) are continuous and at every finite $t$ at least one is nonzero. Indeed, if all tests vanished there, $K_{it}$ would vanish on the positive axis, contradicting its Mellin integral. This rules out any bounded subsequence. [Discreteness](Maass/BasisDensity.lean#L57) follows before using Kuznetsov.

### The spectral construction

There are two reductions to operator questions. [Joint.Family.basis](Maass/JointKernels.lean#L130) accepts commuting bounded symmetric operators with a sequence of compact members whose common kernel is zero. On a nonzero eigenspace of any compact member, all the operators can be diagonalized simultaneously. A vector perpendicular to the resulting span is killed by every compact member of the sequence and must vanish. Compactness gives countability by taking a union over the sequence and over positive thresholds tending to zero. [Joint.mode_basis](Maass/JointKernels.lean#L198) applies this on the cusp space. Lean constructs [reflection](Maass/Reflection.lean) and the [bounded symmetric Hecke operators](KUZNETSOV.md#the-hecke-operators-on-the-quotient). For a commuting family containing those operators, [Joint.with_operators](Maass/HeckeRepresentatives.lean) obtains pointwise parity and the normalized Hecke eigenrelations from the Hilbert space equations. The [smoothing reduction](Maass/JointSmoothing.lean) proves commutation among the Hecke operators and reflection given a separating sequence of compact smoothing operators commuting with them. The [first-mode equation](KUZNETSOV.md#the-spectral-parameter-and-the-first-mode) suffices for this route. Lean derives this equation and decay from an [integral identity](KUZNETSOV.md#from-the-radial-integral-to-the-differential-equation) and proves the sign of the spectral parameter and the Bessel formula. The [Gaussian convolution formula](Maass/RadialConvolution.lean) gives this integral at frequency one. The [compactness proof](KUZNETSOV.md#compactness-in-the-cusp) uses cancellation of the constant term. [Commutation](KUZNETSOV.md#commutation-of-the-gaussian-operators) follows from the affine change of variables and an identity between the radial transforms. The [concrete Gaussian family](KUZNETSOV.md#the-gaussian-operators-on-the-modular-surface) has the required action, regularity and separation.

The second reduction is an alternative, conditional construction using a single injective resolvent with a norm bound. The proof uses the first construction.

Lean [constructs the cusp space](KUZNETSOV.md#the-level-one-cusp-space) and proves its infinite dimensionality. On this space, [cuspOperator](Maass/OddCusp.lean#L228) takes a square-integrable kernel on the product of the modular surface with itself and compresses its integral operator by the inclusion and its adjoint. [cuspOperator_basis](Maass/OddCusp.lean#L252) specializes the following argument to this compression.

[KernelModel.basis](Maass/Cuspidal.lean#L298) constructs a Hilbert basis indexed by the natural numbers and proves `Discrete` for its spectrum. Neither Kuznetsov nor an explicit formula enters this proof. Here is the precise reduction.

1. On an infinite-dimensional complex Hilbert space $H$, take an injective positive bounded operator $R$ with $\|R\|\le 4/5$. Supply a factorization $R=V T_K U$ through $L^2(X,\mu)$ with $\mu$ sigma-finite and $K \in L^2(X\times X)$. The [Spectra theorem](SOURCES.md#spectra) proves $T_K$ compact. [Composition](Maass/Cuspidal.lean#L216) gives compactness of $R$.
2. Supply a countable family of bounded symmetric operators commuting with one another and with $R$. The intended operators are the Hecke operators at indices $n\ge1$. Index zero is available for reflection. Each nonzero eigenspace of $R$ is finite-dimensional and stable under the family. [Simultaneous diagonalization](Maass/Cuspidal.lean#L237) there and the compact spectral theorem give a dense span of joint eigenvectors. Injectivity removes the kernel.
3. Choose an orthonormal basis of every joint eigenspace. At each $\epsilon>0$ the images of distinct basis vectors with $|z|\ge\epsilon$ under $R$ are at least $\epsilon$ apart. Compactness makes this set [finite](Maass/Cuspidal.lean#L23), counting multiplicity. The union over $\epsilon=1/(n+1)$ is countable, and infinite dimension makes it infinite. [Enumeration](Maass/Cuspidal.lean#L86) produces a Hilbert basis without assuming separability or a counting law.
4. For $R=(1+\Delta)^{-1}$ and an eigenvalue $z$ of $R$, [put](Maass/Cuspidal.lean#L165) $t=\sqrt{1/z-5/4}$. Positivity, injectivity and the norm bound give $0<z\le4/5$. The same finiteness argument gives $t_n\to\infty$ in any enumeration. The squared norms equal one and $|\lambda_n(m)|\le\|T_m\|$.

The [combined reduction](Maass/BoundedModes.lean#L142) chooses the first coefficients and the zero lists after choosing the basis. The conclusion includes the first-mode identities and Mellin data for that same spectrum, along with both density limits. To use this alternative one would have to realize the resolvent by such a kernel and verify positivity, injectivity, the spectral gap and the Hecke operator properties. The bound $4/5$ encodes $\Delta\ge1/4$. No lower bound for the modular Laplacian follows from compactness alone. A factorization on the cuspidal space suffices, so this approach makes no compactness assumption on the continuous spectrum.

### The explicit formula

[HeckeData.formula](Maass/ExplicitFormula.lean#L67) proves the [explicit formula used in the averaging proof](Maass/TracePowers.lean#L199). The data for a given spectrum are fixed before choosing $F$, $T$ or the support bound $b$. Write $\Lambda_u$ for the completed function, $t=t_u$ and $\delta\in\{0,1\}$ for the parity. The precise inputs are as follows.

* Each $\Lambda_u$ is entire and satisfies $\Lambda_u(1-z)=\epsilon_u\Lambda_u(z)$ with $\epsilon_u\ne0$. Its zeros lie in $0\le\Re z\le1$. The [list of zeros](Maass/ZeroContour.lean#L95) contains each zero as many times as its analytic order. Its count through height $V\ge1$ is $O_u(V^2)$.
* Fix a common $c>1$. For each form there is a [sequence of heights](Maass/ZeroContour.lean#L266) $Y\to\infty$ such that the two horizontal segments from $1-c$ to $c$ at heights $\pm Y$ avoid zeros and $|\Lambda_u'/\Lambda_u|\le K_u Y$ there. The constants and heights can depend on the form.
* On $\Re z=c$, the [logarithmic derivative](Maass/ExplicitFormula.lean#L18) has the following expansion with an absolutely convergent prime-power series. Here $\psi=\Gamma'/\Gamma$.

$$
\frac{\Lambda'_u}{\Lambda_u}(z)
= \frac12\sum_{\pm}\psi\left(\frac{z+\delta\pm it}{2}\right)
  -\log\pi-\sum_p\sum_{j\ge1}(\log p)\,a_u(p,j)\,p^{-jz}.
$$

The [coefficient](Maass/EulerLine.lean#L99) is $\lambda_u(p)$ at $j=1$, $\lambda_u(p^2)-1$ at $j=2$, and $\lambda_u(p^j)-\lambda_u(p^{j-2})$ at higher powers. The expansion specifies the function on a single line. It contains no zero sum or test function.

**Counting the zeros.** Set $H(z)=\int F(v)e^{Lv(z-1/2)}\,dv$, with $L=2\log T$. The [weighted argument principle](Maass/Contour.lean#L666) gives the finite sum in each rectangle. The [matching of multiplicities](Maass/ZeroContour.lean#L130) groups the list by the complex value of each zero. Fourth-order decay and the quadratic count give [absolute convergence](Maass/ZeroContour.lean#L173). Evenness of $F$ and the functional equation make the oriented vertical integrals equal. At the selected heights the horizontal integrals are $O_{u,F,T}(1/Y)$. The [limiting identity](Maass/ZeroContour.lean#L330) is

$$
\sum_j H(\rho_{u,j})
=\frac1\pi\int_{\mathbb R} H(c+iy)\frac{\Lambda_u'}{\Lambda_u}(c+iy)\,dy.
$$

**Evaluating the prime powers.** [Fourier inversion](Maass/EulerLine.lean#L49) applied to $F(v)e^{Lv(c-1/2)}$ gives, for every real $x$,

$$
\int_{\mathbb R} H(c+iy)e^{-x(c+iy)}\,dy
=\frac{2\pi}{L}F(x/L)e^{-x/2}.
$$

Apply this at $x=j\log p$. Lean [justifies termwise integration](Maass/EulerLine.lean#L161) and uses support to [recover the finite sums](Maass/EulerLine.lean#L218) with the exact factor $-2$ in front of `heckeEuler`.

**Bounding the gamma remainder.** The [digamma series](Maass/Digamma.lean#L327) gives a [uniform estimate](Maass/Digamma.lean#L462) for $\Re w\ge1/4$,

$$
\left|\psi(w)-\log(1+|w|)\right|\le 15+|\gamma|.
$$

Splitting at $\lceil |w|\rceil+1$ isolates a harmonic sum. The remaining finite sum of reciprocals has norm at most 9, the tail at most 4, and replacing the harmonic sum by the logarithm costs at most 2. This works when $y$ is close to either $t$ or $-t$. On $1/2\le\Re z\le c$ the two gamma terms together, including $-\log\pi$, differ from $\frac12\log(1+t^2)$ by $O_c(1+y^2)$. The [contour shift](Maass/GammaLine.lean#L234) moves this remainder to $\Re z=1/2$. There the product with $H$ is bounded by $C_{F,c}/(1+L^2y^2)$. [Integration](Maass/GammaLine.lean#L269) gives an error $O_{F,c}(1/\log T)$ uniform in $u$. The frequency-zero calculation gives the conductor term. Thus [the per-form sum](Maass/ExplicitFormula.lean#L57) equals

$$
F(0)\frac{\log(1+t^2)}{L}
-2\sum_p\sum_{j\ge1}\frac{(\log p)\,a_u(p,j)}{L p^{j/2}}
F\left(\frac{j\log p}{L}\right)+O_{F,c}(1/\log T).
$$

The [combined proof](Maass/ExplicitFormula.lean#L108) takes the operator model, the prime-power trace identity and these analytic data. It constructs the joint basis and derives the explicit formula on that basis before averaging.

### Constructing the completion by Mellin transform

[KernelModel.from_mellin](Maass/MellinCompletion.lean#L191) supplies the completed functions in the preceding proof from [normalized Fourier data](Maass/MellinCompletion.lean#L57). The new hypotheses refer to a locally integrable function $f$ on the positive real axis, intended to come from the restriction of an even form or the horizontal derivative of an odd form. For $\delta=0$ or $1$ define

$$
B_{\delta,t}(y)=4y^\delta K_{it}(2\pi y),\qquad
f(y)=\sum_{n\ge1}\lambda_u(n)B_{\delta,t}(ny).
$$

We use [Schläfli's integral](Maass/MellinK.lean#L19) to define $K$ on positive arguments. The [Mellin calculation](Maass/MellinK.lean#L211) gives

$$
\mathcal M B_{\delta,t}(s)
=\pi^{-(s+\delta)}
\Gamma\left(\frac{s+\delta-it}{2}\right)
\Gamma\left(\frac{s+\delta+it}{2}\right)
\quad(\Re s>0).
$$

The factor 4 cancels the factor $1/4$ coming from the change of scale. The [integral of the norm](Maass/MellinK.lean#L232) of each term scales by $|\lambda_u(n)|n^{-\Re s}$. Absolute convergence of the ordinary Dirichlet series for $\Re s>1$ therefore gives the [product formula](Maass/MellinK.lean#L262) for $\Lambda_u(s)=\mathcal M f(s)$ there. The [logarithmic derivative of the product](Maass/MellinCompletion.lean#L122) recovers exactly the two shifted digamma terms and $-\log\pi$.

Assume rapid decay of $f$ at infinity and $f(1/y)=\epsilon y f(y)$ for $y>0$ with $\epsilon\ne0$. Lean derives [rapid decay at zero](Maass/MellinCompletion.lean#L73), entireness, and $\Lambda_u(1-s)=\epsilon^{-1}\Lambda_u(s)$. Nonvanishing of the ordinary Dirichlet series on $\Re s>1$ then confines the zeros to the [closed strip](Maass/MellinCompletion.lean#L116).

[Axis.profile](Maass/AxisInversion.lean#L116) proves the hypotheses above for any bounded nonzero cuspidal Hecke eigenfunction of definite parity with the specified first Bessel mode. For the normalized coefficients $g(n)$ put

$$
U_\delta(y,x)=4\sum_{n\ge1}g(n)(ny)^\delta K_{it}(2\pi ny) C_\delta(2\pi nx),
\qquad C_0(v)=\cos v,\quad C_1(v)=\frac{\sin v}{v},
$$

with $C_1(0)=1$. [Uniform majorants](Maass/AxisSeries.lean#L97) give continuity on the upper half-plane and rapid decay on the axis. [Pairing the frequencies](Maass/AxisExpansion.lean) recovers the conjugate wave as a nonzero constant times $\sqrt y\,U_\delta(y,x)$ times $1$ for even forms or $-2\pi i x/y$ for odd forms. Under $z\mapsto-1/z$, the ratio $x/y$ changes sign. Cancel the prefactor at $x\ne0$ and [take the limit](Maass/AxisInversion.lean#L83) as $x\to0$. Thus $f(y)=U_\delta(y,0)$ satisfies $f(1/y)=(-1)^\delta y f(y)$ even in the odd case, where the wave itself vanishes on the axis.

### The Dirichlet series of a joint eigenfunction

Let $W$ be a nonzero continuous cuspidal wave of definite reflection parity with $T_nW=\overline{g(n)}W$. The [first mode](Maass/HeckeParity.lean#L94) is nonzero at some height. Otherwise the Hecke formula forces every positive mode to vanish. Reflection gives the negative modes and cuspidality gives the constant term, contradicting Fourier uniqueness. The [product law](Maass/HeckeRelations.lean#L70) follows by applying the Hecke formula at that height. In particular $g(1)=1$, the coefficients are multiplicative on coprime arguments, and $g(p)g(p^{k+1})=g(p^{k+2})+g(p^k)$.

Suppose also that $|W|\le B$. For $\sigma>1$, choose $b$ large enough that $C=\int_0^b y^{\sigma-2}|c_1(W,y)|^2\,dy>0$. The [horizontal Bessel inequality](Maass/HeckeMean.lean#L48) and the first-mode identity give, for every $N$,

$$
 C\sum_{n=1}^N\frac{|g(n)|^2}{n^\sigma}
 \le \int_0^b y^{\sigma-2}\sum_{n=1}^N |c_n(W,y)|^2\,dy
 \le B^2\int_0^b y^{\sigma-2}\,dy .
$$

This proves [absolute convergence](Maass/HeckeMean.lean#L194). The recurrence gives inverse Euler factors $1-g(p)p^{-s}+p^{-2s}$. Their [convergent product](Maass/HeckeProduct.lean#L79) times the Dirichlet series equals one. [CuspEigen.profile](Maass/HeckeParity.lean#L140) supplies these two analytic facts to the Mellin construction from the stated geometric hypotheses.

[PrimeLog](Maass/PrimeLogSeries.lean#L148) proves absolute convergence of the logarithmically weighted prime-power series on $\Re s>1$. It separates the leading term from the shifted recurrence term and bounds both by ordinary Dirichlet series. [Differentiation of the product](Maass/EulerDerivative.lean#L124) gives the logarithmic derivative on every such line.

### Obtaining boundedness from the quotient norm

The upper bound on $W$ used above follows from the geometry. Let $z=x+iy$ lie in the fundamental region. For every nonidentity cell with lower row $(c,d)$ indexed by $c\ge1$, a unit modulo $c$ and $k\in\mathbb Z$, [the translated height](Maass/StripWeight.lean) is at most $8/(c^2(1+|k|))$. Raising this to a power $\sigma>1$ gives a summable majorant since there are at most $c$ units modulo $c$. Truncating the identity cell at height $b$ and unfolding therefore gives

$$
\int_0^b y^{\sigma-2}\int_0^1 |W(y,x)|^2\,dx\,dy < \infty .
$$

Bessel's inequality and the first-mode scaling now give [absolute convergence on the right half-plane](Maass/SquareModes.lean) from square integrability alone for a joint Hecke eigenfunction with nonzero first mode. On $y\ge1/2$, the decay of $K_{it}(2\pi ny)$ and absolute convergence at $s=2$ bound the sum of the absolute values of the Fourier coefficients uniformly. Every orbit meets this region. [Modular reduction](Maass/BoundedModes.lean#L122) thus gives a bounded representative on the whole upper half-plane.

### Zero counts and contours

Write $L$ for the completed transform and $a=3-\delta+iT$. The [bounds on gamma factors](Maass/CompletedEdges.lean) and the functional equation give upper bounds on the edges of a fixed strip. Applying Phragmén–Lindelöf to the square of the completion with exponential weights and a polynomial denominator gives the [disk estimate](Maass/CompletedStrip.lean) for a constant $D\ge1$ depending on the form,

$$
\max_{|z-a|\le30}|L(z)| \le |L(a)|e^V,\qquad V=D\sqrt{1+|T|}.
$$

[Remove all zeros](Maass/LocalFactors.lean) at distance at most 10, counted with analytic multiplicities. If their number is $N$, their monic product has modulus at least $20^N$ on the outer circle and at most $10^N$ at $a$. The maximum modulus principle on the quotient gives $N\log 2\le V$. The quotient has a holomorphic logarithm in the smaller disk. [Borel–Carathéodory and Cauchy](Maass/LocalDerivative.lean) bound its logarithmic derivative by $3V$ within distance 5. Restoring the factors gives $|L'/L|\le N/d+3V$ at distance at least $d$ from each removed zero.

[A grid argument](Maass/AvoidZeros.lean) produces $Y\in[T,T+1]$ for every $T\ge1$ with both horizontal edges avoiding the zeros and $|L'/L|\le66D^2Y$ on $-1\le\Re z\le2$. [Covering the strip](Maass/BoxCount.lean) gives at most $16DT^2$ zeros up to absolute height $T$.

On the right edge, the [digamma estimate and the Euler expansion](Maass/VerticalGrowth.lean) give $\Re(L'/L)(2+iy)\ge \log(1+|y|)-C$. The two vertical edges reinforce each other by the functional equation. Their contribution eventually exceeds any fixed multiple of $Y$, while the horizontal edges contribute $O(Y)$. The [argument principle](Maass/InfiniteZeros.lean) therefore gives infinitely many zeros. The proof indexes the pairs consisting of a zero and a copy number below its order by $\mathbb N$, proving the multiplicity and cutoff identities for this enumeration.

## 1. A fourth moment in place of Weil's bound

Let $K(a,b)$ be the [finite sum](Maass/Kloosterman.lean#L228) over units $x$ modulo $c$ of the standard additive character evaluated at $ax+bx^{-1}$. [Orthogonality in both variables](Maass/Kloosterman.lean#L265) gives

$$
\sum_{a,b\bmod c}|K(a,b)|^4 = c^2\,N(c),
$$

where $N(c)$ counts quadruples of units $x,y,u,v$ satisfying $x+y=u+v$ and $x^{-1}+y^{-1}=u^{-1}+v^{-1}$. Each quadruple gives a solution of

$$
(x+y)(x-u)(y-u)=0 \pmod c.
$$

The three factors determine $2u$ modulo $c$. The [encoding](Maass/Kloosterman.lean#L167) keeps one more bit, $\lfloor 2\operatorname{val}(u)/c\rfloor$, to recover $u$ even for even $c$. For a triple with product zero, split $c=d_1d_2d_3$ so each $d_i$ divides its coordinate. There are at most $\tau(c)^2$ choices, each covering $c^2$ triples. Thus [`collision_card`](Maass/Kloosterman.lean#L193) gives $N(c)\le2\tau(c)^2c^2$.

For every unit $a$, $K(a,a^{-1}n)=K(1,n)$. These $\varphi(c)$ terms in the fourth moment, together with the proved estimates $c\le \tau(c)\varphi(c)$ and $\tau(c)^6\ll c$, yield $|K(1,n)|^8\ll c^7$. The resulting [bound](Maass/Kloosterman.lean#L329) is uniform in $n$ and valid for every positive modulus.

$$
\frac{|S(1,n;c)|}{c}\ll c^{-1/8}.
$$

## 2. The weight, Fourier moments and sum over moduli

[`PaleyWiener`](Maass/Application.lean#L146) specifies a nonzero $h$ with a real even entire square root, vanishing derivatives through order $2M-1$ and an inverse Fourier integral supported in $[-1/4,1/4]$ on the frequency side. The proof uses the identity theorem on the square root and its conjugate reflection to show it is real on the imaginary axis. Thus $h(iv)\ge0$. [`PaleyWiener.data`](Maass/Application.lean#L236) also gives $h(z)=z^{2M}g(z)$ for entire $g$ and $|h(iv)|\ll e^{\pi |v|/2}$.

[Window](Maass/Window.lean) removes the singularity of $\sinh(\pi v)/v$, proves the smooth factorization of $W$ by $v^{2M}$, and derives
$|W(v)|e^{|v|}(1+v^2)^4\ll v^2$.
Together with the reciprocal estimate proved in Section 3, this yields [the required bounds](Maass/Window.lean#L231) for the continuous weight, including the tail beyond $T\log^2T$.

Set $B_T(t)=tW(t/T)\tanh(\pi t)$ and $f_T(x)=(2/\pi)B_T(\pi x)$. In mathlib's Fourier convention the [transform](Maass/Theorem12.lean#L51) is

$$
G_T(v)=\widehat f_T(v)=\frac{2}{\pi^2}\int_{\mathbb R}B_T(t)\cos(2tv)\,dt.
$$

The [short-strip proof](Maass/StripEstimate.lean#L609) constructs the extension
$H_T(z)=U_T(z)\tanh(\pi^2 z)$ with $U_T(z)=(2T/\pi)B(\pi z/T)$ and
$B(z)=z^2h(iz)/\sinh(\pi z)$, filling the singularity at zero. For $|\Im z|\le31/64$, the [Fourier bound](Maass/StripEstimate.lean#L141), exponential growth of the denominator and vanishing at zero give [decay](Maass/StripEstimate.lean#L191) and [a bound at the origin](Maass/StripEstimate.lean#L225),

$$
|B(z)|\ll(1+(\Re z)^2)^{-1},\qquad |B(z)|\ll |z|^{2M+1}.
$$

Fix a center $x+iy$ with $|y|\le15/(32\pi)$. Take $s=1$ when $x\ge0$ and $s=-1$ otherwise. Keep $s$ constant while differentiating the two terms in

$$
H_T=sU_T+U_T(\tanh(\pi^2z)-s).
$$

For the first term use Cauchy's inequality on a circle of radius $T/256$. For the second use radius $1/256$, where [the difference from the sign](Maass/StripEstimate.lean#L409) is $O(e^{-|x|})$. The factor $U_T$ on this smaller circle is $O(T^{-2M}(1+|x|)^{2M+1})$. [Combining the bounds](Maass/StripEstimate.lean#L503) gives

$$
|H_T^{(j)}(x+iy)|\ll_j
\frac{T^{1-j}}{1+(x/T)^2}+\frac{T^{-2M}}{1+x^2}.
$$

This gives the vertical tail bound for fixed $T$. For the bottom boundary value $g_T$ it gives [integrability of the derivatives](Maass/StripEstimate.lean#L535), with $\|g_T\|_1\ll T^2$ and $\|g_T^{(2M+2)}\|_1\ll T^{-2M}$.

[Cauchy's theorem on rectangles](Maass/Strip.lean#L95) and the [transform of the derivatives](Maass/Strip.lean#L175) give

$$
|G_T(v)|e^{15|v|/16}\ll T^2(1+(Tv)^2)^{-M-1}.
$$

The shift in the original $t$ coordinate is $15/32$, short of the first pole at distance $1/2$. This avoids the residue calculation in Alpöge and Miller, Proposition 3.3, equation (34). [Differentiating the Fourier inversion identity](Maass/Fourier.lean#L140) uses the zero of $f_T$ at the origin. [`transform_moments`](Maass/Fourier.lean#L216) proves

$$
\int v^jG_T(v)\,dv=0\quad(0\le j\le 2M),\qquad
\int |G_T(v)|\, |v|^{2M}e^{15|v|/16}\,dv\ll T^{1-2M}.
$$

[`oscillatory_bound`](Maass/Kernel.lean#L255) uses the signed moments to cancel the Taylor polynomial in the change of phase. In the tail it interpolates between the bounds $2$ and $Xe^{|v|}$ for the cosine difference. This gives, for all $X>0$,

$$
\left|\int G_T(v)\cos(X\cosh v)\,dv\right|
\ll T^{1-2M}\left(X^{15/16}+X^M\right).
$$

At $X=4\pi\sqrt n/c$ the arithmetic saving combines with the small-$X$ exponent to give the [summable majorant](Maass/Density.lean#L218) $c^{-1/8-15/16}=c^{-17/16}$. The two weighted prime blocks have powers $1-2M+b(M+1)$ and $1-2M+bM$ of $T$. [Both are below 2](Maass/Density.lean#L390) throughout the required range.

## 3. The continuous prime sum

The hard continuous term is the sum over primes. [Liu and Qi, Remark A.2](https://arxiv.org/pdf/1908.06348v2#page=19) discuss the problem with estimating it one prime at a time. [`prime_eisenstein`](Maass/PrimeMean.lean#L244) proves directly that

$$
\int_{\mathbb R}\frac{W(t/T)}{\pi|\zeta(1+2it)|^2}
\sum_{p\le T^{2b}}\frac{\log p}{2\log T\sqrt p}
F\left(\frac{\log p}{2\log T}\right)2\cos(t\log p)\,dt=o(T^2)
$$

whenever $0<b<2$ and $F$ is bounded. The proof has three steps.

### A lower bound for zeta

For $\Re s\ge1$, $s\ne1$, [`closed_bound`](Maass/Reciprocal.lean#L132) proves

$$
\left|\zeta(s)-\sum_{n<K}n^{-s}\right|\le \frac{2|s|}{K}+\frac{1}{|1-s|}.
$$

It compares the sum with an integral on each unit interval and passes to the boundary from the right. For $U=|y|$ large, put $\ell=\log U$, $\delta=\ell^{-12}$ and $K=\lceil U^2\rceil$. If $|\zeta(1+iy)|\le\ell^{-10}$, the [change in the finite sum](Maass/Reciprocal.lean#L188) is at most $\delta\log K(1+\log K)$ when shifting right by $\delta$. Thus $|\zeta(1+\delta+iy)|\le31\ell^{-10}$. The bounds at $1+\delta$ and $1+\delta+2iy$ are $5\ell^{12}$ and $13\ell$. The [3–4–1 product inequality](Maass/Reciprocal.lean#L238) now gives the [contradiction](Maass/Reciprocal.lean#L300)

$$
1\le |\zeta(1+\delta)|^3|\zeta(1+\delta+iy)|^4|\zeta(1+\delta+2iy)|
\le 5^3\cdot31^4\cdot13\,\ell^{-3}.
$$

At bounded heights the residue at 1 supplies the removable extension of the reciprocal. The proof also bounds mathlib's assigned value at the pole separately. [The global estimate](Maass/Reciprocal.lean#L406) is
$1/(\pi|\zeta(1+2it)|^2)\ll(1+\log(1+|t|))^{20}$.

### Approximating the reciprocal by a Möbius sum

Set $N=\lceil T\rceil$, $V=1+\log N$ and $R=NV^2$. Write

$$
M(t)=\sum_{n\le N}\mu(n)n^{-1-2it},\qquad
Z(t)=\sum_{n\le N^4}n^{-1-2it},\qquad E(t)=M(t)Z(t)-1.
$$

[Möbius inversion](Maass/Mobius.lean#L116) cancels every coefficient of $E$ up to $N$. The remaining coefficients are bounded by $\tau(n)/n$ up to $N^5$. For $|k|\ge1$ and $|a_n|\le B/n$, an [elementary mean-square estimate](Maass/MeanSquare.lean#L173) gives

$$
\int_{-R}^R\left|\sum_{n\le X}a_n n^{ikt}\right|^2dt
\le 2R\sum_{n\le X}|a_n|^2+4B^2(1+\log X)^2
$$

for integral $X\ge1$. Indeed, for $m<n$ the cross term is bounded by $2B^2/(m(n-m))$, which sums by two harmonic sums. Since $\tau(n)\ll_\varepsilon N^\varepsilon$ on the indicated range, [`residual_bound`](Maass/Mobius.lean#L244) gives $\int_{-R}^R|E|^2\ll_\varepsilon N^{2\varepsilon}V^2$.

Let $w_T(t)=W(t/T)/\pi$. The [weight bounds](Maass/PrimeMean.lean#L70) give $|w_T(t)|\ll\min(1,|t|/N)$ and $|w_T'(t)|\ll1/N$. In particular the weight absorbs the $1/|2t|$ term in the approximation of $\zeta(1+2it)$, even as $t$ tends to zero. On $[-R,R]$ the [weighted error](Maass/Mobius.lean#L371) satisfies

$$
|w_T(t)|\,\bigl\lvert |\zeta(1+2it)|^{-2}-|M(t)|^2\bigr\rvert
\ll V^{21}(|E(t)|+1/N).
$$

### Pairing with the prime sum

Take $d=\max(3/2,b)$ and $\varepsilon=(2-d)/2$. Each sign of the cosine gives a polynomial with coefficients $O(1/\sqrt p)$, supported on $p\le N^{2d}$. The mean-square bound with $B\ll N^d$ gives $O(N^{2d}V^3)$ for its squared integral norm. [Pairing this with the error](Maass/Twisted.lean#L324) costs $O(N^{d+\varepsilon}V^{24})$.

For the remaining integral with weight $w_T|M|^2$, split at $4N^2$.

* For [smaller primes](Maass/Twisted.lean#L245) use the same estimate with $B\ll N$, together with $|M|\le V$. This costs $O(N^{3/2}V^5)$.
* For [larger primes](Maass/Twisted.lean#L231) the frequencies after expansion are $\pm\log p+2\log n-2\log m$ with $m,n\le N$. Their [absolute values are at least $\log4$](Maass/Twisted.lean#L192). Integration by parts costs $O(V^2)$ per frequency. The two Möbius sums cost at most $V^2$ in absolute value and the sum of the prime coefficient norms is $O(N^dV)$.

The tail beyond $R$ costs $O(1)$ by the exponential decay of the weight. The [resulting exponent](Maass/PrimeMean.lean#L162) is $d+\varepsilon=(d+2)/2<2$. No zeta zero count or shifted explicit formula enters the estimate.

The earlier route through [zeta multiplicities](Maass/Application.lean#L47), [Ingham's bound](Maass/LevelOne.lean#L227) and [a cutoff for the shifted formula](Maass/Application.lean#L414) remains in [`theorem12`](Maass/StripEstimate.lean#L618). That route still assumes a density estimate and a full shifted formula. Neither is needed by the two proofs in Section 4.

## 4. The prime-square constant and the other Euler terms

[`first_mertens`](Maass/Mertens.lean#L154) proves $\sum_{p\le x}\log(p)/p=\log x+O(1)$ for $x\ge1$ using the von Mangoldt convolution identity and Chebyshev's upper bound for $\psi$. [Partial summation and dominated convergence](Maass/Mertens.lean#L275) give

$$
\frac{1}{\log T}\sum_{p\le T^b}\frac{\log p}{p} F\!\left(\frac{\log p}{\log T}\right)
\longrightarrow \int_0^b F(x)\,dx = \frac{\phi(0)}2.
$$

The local identities give $\alpha_p^2+\beta_p^2=\lambda_{p^2}-1$. The $-1$ produces exactly the sum above after multiplication by the coefficient in the explicit formula. [`square_correction`](Maass/Theorem12.lean#L14) checks the normalization. This asymptotic requires no spectral input or prime number theorem.

### Main proof using all prime powers

For $j\ge3$, [the Hecke recurrence](Maass/TracePowers.lean#L296) gives

$$
\alpha_p^j+\beta_p^j=\lambda_{p^j}-\lambda_{p^{j-2}}.
$$

[`sum_higher`](Maass/TracePowers.lean#L36) averages the difference before taking absolute values. Neither index equals 1, so the diagonal vanishes. In the continuous term, the [divisor sum](Maass/TracePowers.lean#L413) at $p^j$ contains all terms at $p^{j-2}$ plus the two endpoints. Their difference is [exactly](Maass/TracePowers.lean#L416) $2\cos(jt\log p)$.

There are $O(\log T)$ exponents. A nonzero weight forces $p^j\le T^{2b}$ and the sum uses only $p\le T^b$. The [off-diagonal bound](Maass/TracePowers.lean#L65) for the weighted sum is $O(T^{1-2M+bM}\log T)$. For the continuous term use $p^{-j/2}\le1/p$ and Cauchy–Schwarz to bound $\sum_{p\le T^b}1/p$ by $O(T^{b/2})$. This gives [a total bound](Maass/TracePowers.lean#L123) of $O(T^{1+b/2}\log^{21} T)$. [Both contributions are $o(T^2)$](Maass/TracePowers.lean#L167). This route only uses boundedness in $u$ for each fixed Hecke index. No uniform exponent for the local parameters enters the argument.

### Alternative proof using only the first two powers in Kuznetsov

[`two_power_density`](Maass/TracePowers.lean#L356) takes [`TraceFormula`](Maass/Density.lean#L664) at $1,p,p^2$ and the per-form [`AllPowersFormula`](Maass/PrimePowers.lean#L135) in local parameters. It also takes [`LocalFactors`](Maass/PrimePowers.lean#L15), which requires the first two Hecke identities, $\alpha_p\beta_p=1$ and $|\alpha_p|,|\beta_p|\le p^{1/8}$. The [Kim–Sarnak bound](https://doi.org/10.1090/S0894-0347-02-00410-1) would suffice.

For $j\ge3$, the local terms before division by $\log T$ are then bounded by a constant times $p^{-17/16}(2^{-3/8})^{j-3}$. [`high_powers_bound`](Maass/PrimePowers.lean#L102) sums this majorant uniformly over the forms and [`per_form`](Maass/PrimePowers.lean#L141) derives the two-block formula. [`density_of_either_formula`](Maass/TracePowers.lean#L310) uses [the direct estimates](Maass/PrimeMean.lean#L265) for the first two powers and carries out the final division for both proofs.

## 5. Mass, summability and the conductor

For $n=1$, [`mass_limit`](Maass/Density.lean#L671) gives the leading mass $\pi^{-2}T^2\int |v|W(v)\,dv$ by dominated convergence and the two error estimates. The proof uses neither a Weyl upper bound nor a per-form explicit formula. Positivity of the leading constant gives eventual nonvanishing. This also forces convergence of the defining trace series, since Lean assigns zero to a nonsummable infinite sum.

A positive interval $[a,d]$ for $W$ controls the harmonic mass on $[aT,dT]$. [`cumulative_bound`](Maass/Weyl.lean#L109) sums on geometric scales down to a bounded interval to obtain

$$
\sum_{t_u\le V}\omega_u\ll 1+V^2.
$$

For $t_u>3T$ the smoothing factor $(1+(t_u/T)^2)^{-2}$ is at most one eighth of the same factor at scale $2T$. [A recurrence on finite subsums](Maass/Weyl.lean#L169) therefore gives an $O(T^2)$ bound for the smoothed mass. [Summability of the weighted Hecke traces](Maass/Weyl.lean#L213) follows from the fixed-index bounds.

The [log-weight estimate](Maass/Density.lean#L750) holds even for $t=0$ and gives

$$
|W(t/T)|\left(1+|\log(1+t^2)-2\log T|\right)
\ll (1+(t/T)^2)^{-2}.
$$

The [averaging argument](Maass/TracePowers.lean#L235) proves summability of the residual series and controls its sum by $O(T^2/\log T)$. The normalized numerator and denominator then give the desired limit.

## Checking the result

Run `lake build` from the repository root, followed by `lake env lean --run CheckDependencies.lean`. The [dependency check](CheckDependencies.lean) follows project declarations in the compiled terms and tests which route each theorem uses. The output of `#print axioms` identifies the logical dependencies of each proof. The checker also verifies the three expected logical axioms for each target. The [basis construction](Maass/GaussianSeparation.lean#L108) supplies the input to `ModeBasis.density`. [Unconditional.lean](Maass/Unconditional.lean) closes the proof and prints the axioms of both final theorems. The alternative hypotheses remain in the types of `geometric_density`, `mode_density`, `first_density`, `packet_density`, `KernelModel.scalar_density`, `KernelModel.spectral_density` and `KernelModel.from_plancherel`. The intermediate results `KernelModel.from_completion` and `KernelModel.from_mellin` take Kuznetsov directly.
