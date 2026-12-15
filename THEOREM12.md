# The harmonic one-level density

The target is [Alpoge–Miller, Theorem 1.2](https://arxiv.org/pdf/1301.5702v2#page=6), with the harmonic normalization on [page 4 of the review](review/Alpoge.pdf#page=4). The main Lean result is [`Maass.Density.harmonic_one_level`](Maass/TracePowers.lean#L474). It is a **conditional theorem**. Its arguments display the outstanding inputs. Constructing them for the level-one Maass spectrum remains open in this project.

## Statement and conventions

Write $F=\widehat\phi$, with $\phi(z)=\int_{\mathbb R} F(v)e^{2\pi ivz}\,dv$. The input is a smooth even $F$ whose closed support lies in $(-r,r)$, where $M\ge4$ and $r=2-2/(2M+1)$. Choose $0<b<r$ with support in $[-b,b]$ and put $L=2\log T$. For a form $u$ with spectral parameter $t_u$ and first Fourier coefficient $a_1(u)$, take

$$
\omega_u=\frac{|a_1(u)|^2}{\cosh(\pi t_u)\|u\|_2^2},\qquad
W(v)=\frac{v\,\mathrm{Re}\,h(iv)}{\sinh(\pi v)},\qquad W(0)=0.
$$

Under the hypotheses below the denominator is eventually nonzero. Lean proves the following limit both for real $T\to\infty$ and along $T=2n+1$.

$$
\frac{\displaystyle\sum_u \omega_u W(t_u/T)
 \sum_{\rho_u}\phi\!\left(\frac{L(\rho_u-1/2)}{2\pi i}\right)}
{\displaystyle\sum_u\omega_u W(t_u/T)}
\longrightarrow F(0)+\frac{\phi(0)}2.
$$

The [statistic](Maass/Density.lean#L610) uses complex arguments. The real parts of both the Maass zeros and the zeta zeros may differ from $1/2$.

## Where the proof stands

The main proof uses Kuznetsov at every prime power. [`trace_parts`](Maass/TracePowers.lean#L456) separates the first two powers from the higher ones. [`real_density`](Maass/TracePowers.lean#L310) then combines the estimates. The table gives the remaining mathematical inputs for this route.

There is also a [second proof](Maass/Application.lean#L465) for odd $T$ that uses Kuznetsov only at $1,p,p^2$. Section 4 below explains the trade-off.

| Input | Work that remains |
|---|---|
| [`Spectrum`](Maass/Density.lean#L588), [`Discrete`](Maass/Weyl.lean#L13) | Construct a complete level-one Hecke basis of both parities with nonnegative parameters tending to infinity, positive squared norms and bounded eigenvalues at each fixed index. Identify the complex numbers `s.rho u j` with the nontrivial zeros of the corresponding completed $L$-function, with multiplicity. `Spectrum` alone stores arrays of numbers. |
| [`StripBounds`](Maass/Strip.lean#L122) | Construct the holomorphic extension of the scaled integrand to the short strip and prove the boundary and derivative estimates specified below. |
| [`PrimePowerKuznetsov`](Maass/TracePowers.lean#L451) | Establish Kuznetsov at $n=p^j$ for every prime and every $j\ge0$, with the correct constants, the transformation of the paired Bessel integral and the integral interchange. See [Liu–Qi, (A.4)–(A.14)](https://arxiv.org/pdf/1908.06348v2#page=19) and [Streipel, Section 2.1 and Lemma 12](https://arxiv.org/pdf/2202.01911#page=5). |
| [`ReciprocalLog`](Maass/Window.lean#L160) | Bound $1/(\pi\lvert\zeta(1+2it)\rvert^2)$ by a constant times $(1+\log(1+\lvert t\rvert))^2$. |
| [`RightDensity`](Maass/Application.lean#L124) | Prove [Ingham's density estimate](https://arxiv.org/pdf/2507.15184#page=1) for the actual zeta zeros with real part at least $\sigma$ and both signs of the ordinate. |
| [`FullZetaFormula`](Maass/Application.lean#L408) | Prove the shifted zeta explicit formula with all prime powers, the full zero sum by height and an archimedean error $O(1+\log(1+\lvert t\rvert))$ for every shift $t$. |
| [`HeckeFormula`](Maass/TracePowers.lean#L199) | Establish the per-form explicit formula with convergence of the zero sum, all Euler terms expressed through Hecke eigenvalues, the conductor term $F(0)\log(1+t_u^2)/L$ and a uniform gamma error $O(1/\log T)$. |

## 1. A fourth moment in place of Weil's bound

This part is unconditional. Let $K(a,b)$ be the [finite sum](Maass/Kloosterman.lean#L228) over units $x$ modulo $c$ of the standard additive character evaluated at $ax+bx^{-1}$. [Orthogonality in both variables](Maass/Kloosterman.lean#L265) gives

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
Together with the reciprocal zeta input this yields [the required bounds](Maass/Window.lean#L210) for the continuous weight, including the tail beyond $T\log^2T$.

Set $B_T(t)=tW(t/T)\tanh(\pi t)$ and $f_T(x)=(2/\pi)B_T(\pi x)$. In mathlib's Fourier convention the [transform](Maass/Theorem12.lean#L51) is

$$
G_T(v)=\widehat f_T(v)=\frac{2}{\pi^2}\int_{\mathbb R}B_T(t)\cos(2tv)\,dt.
$$

The remaining strip hypothesis requires a holomorphic extension $H_T$ on $-15/(32\pi)\le\Im x\le0$, with $|H_T(\pm R+iy)|\le1/R$ eventually at each fixed $T$. The bottom boundary value $g_T$ must be smooth with integrable derivatives up to $2M+2$ and satisfy

$$
\|g_T\|_1\ll T^2,\qquad \|g_T^{(2M+2)}\|_1\ll T^{-2M}.
$$

Given this input, [Cauchy's theorem on rectangles](Maass/Strip.lean#L95) and the [transform of the derivatives](Maass/Strip.lean#L175) give

$$
|G_T(v)|e^{15|v|/16}\ll T^2(1+(Tv)^2)^{-M-1}.
$$

The shift in the original $t$ coordinate is $15/32$, short of the first pole at distance $1/2$. This avoids the residue calculation in the earlier review. [Differentiating the Fourier inversion identity](Maass/Fourier.lean#L140) uses the zero of $f_T$ at the origin. [`transform_moments`](Maass/Fourier.lean#L216) proves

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

## 3. Zeta zeros and the continuous term

The sum over primes goes inside the Eisenstein integral first. [Liu and Qi, Remark A.2](https://arxiv.org/pdf/1908.06348v2#page=19) discuss the difficulty with an individual estimate.

[LevelOne](Maass/LevelOne.lean#L128) constructs the entire function $\Xi(s)=s(s-1)\Lambda(s)$ with both removable singularities filled in. Its zeros in the open critical strip with $|\Im s|\le V$ form a finite set by compactness and isolated zeros. [`xi_zero_iff`](Maass/Application.lean#L20) and [`zeta_multiplicity`](Maass/Application.lean#L47) connect the list to $\zeta$ itself. Each zero occurs exactly as many times as its analytic order.

Write $N(\sigma,V)$ for the count with $\Re\rho\ge\sigma$. [Reflection](Maass/Application.lean#L105) preserves multiplicity and bounds the count with $1/2+|\Re\rho-1/2|\ge\sigma$ by $2N(\sigma,V)$. Starting from the assumed estimate

$$
N(\sigma,V)\ll_\sigma V^{3(1-\sigma)/(2-\sigma)}\log^5 V,
$$

Lean [changes height](Maass/LevelOne.lean#L227) to $V=2T\log^2 T$. The power of the logarithm increases by at most two. The later estimate allows twelve.

[`zeta_cutoff`](Maass/Application.lean#L414) shows that the distant zeros cost $O(1)$ uniformly for $|t|\le T\log^2 T$. For a shell $V<|\gamma|\le2V$ above the cutoff, both $|\gamma-t|$ and $|\gamma+t|$ are at least $V/2$. [Four integrations by parts](Maass/Application.lean#L306) bound each translated test by $O(T^2/V^4)$. The density input at $\sigma=1/2$ implies the coarse count $O(V^2)$, so the [shell contribution](Maass/Application.lean#L371) is $O(T^2/V^2)$. Summing over successive doublings and taking the limit justifies restricting the formula to the finite list.

[`zeta_powers_bound`](Maass/LevelOne.lean#L56) removes the terms $p^j$ with $j\ge2$ from the shifted explicit formula at uniform cost $O(1)$ by Mertens and a geometric series. [Two integrations by parts](Maass/Theorem12.lean#L161) bound the shifted test at signed displacement $d$ and real offset $a$ by

$$
(\|F\|_1+\|F''\|_1)\frac{T^{2b|d|}}{1+a^2}.
$$

Integrating both translates of each zero costs $2\pi$ before the factor $T^{2b|d|}$. [`weighted_zeros`](Maass/Density.lean#L151) splits $[1/2,1]$ into $N$ fixed bins. At a left endpoint $\sigma$ the exponent satisfies

$$
\frac{3(1-\sigma)}{2-\sigma}+2b(\sigma-1/2)+\frac bN
\le \max(3/2,b)+\frac bN<2
$$

for sufficiently large fixed $N$. This only uses the density bound at finitely many thresholds. [`prime_continuous`](Maass/Density.lean#L527) combines these estimates with the pole and tail bounds to obtain $o(T^2)$. The prime-square integral uses the elementary bound 3 for its continuous coefficient.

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

[`sum_higher`](Maass/TracePowers.lean#L36) averages the difference before taking absolute values. Neither index equals 1, so the diagonal vanishes. In the continuous term, the [divisor sum](Maass/TracePowers.lean#L383) at $p^j$ contains all terms at $p^{j-2}$ plus the two endpoints. Their difference is [exactly](Maass/TracePowers.lean#L386) $2\cos(jt\log p)$.

There are $O(\log T)$ exponents. A nonzero weight forces $p^j\le T^{2b}$ and the sum uses only $p\le T^b$. The [off-diagonal bound](Maass/TracePowers.lean#L65) for the weighted sum is $O(T^{1-2M+bM}\log T)$. For the continuous term use $p^{-j/2}\le1/p$ and Cauchy–Schwarz to bound $\sum_{p\le T^b}1/p$ by $O(T^{b/2})$. This gives [a total bound](Maass/TracePowers.lean#L123) of $O(T^{1+b/2}\log^3 T)$. [Both contributions are $o(T^2)$](Maass/TracePowers.lean#L167). This route only uses boundedness in $u$ for each fixed Hecke index. No uniform exponent for the local parameters enters the argument.

### Alternative proof using only the first two powers in Kuznetsov

[`theorem12`](Maass/Application.lean#L465) takes [`TraceFormula`](Maass/Density.lean#L664) at $1,p,p^2$ and the per-form [`AllPowersFormula`](Maass/PrimePowers.lean#L135) in local parameters. It also takes [`LocalFactors`](Maass/PrimePowers.lean#L15), which requires the first two Hecke identities, $\alpha_p\beta_p=1$ and $|\alpha_p|,|\beta_p|\le p^{1/8}$. The [Kim–Sarnak bound](https://doi.org/10.1090/S0894-0347-02-00410-1) would suffice.

For $j\ge3$, the local terms before division by $\log T$ are then bounded by a constant times $p^{-17/16}(2^{-3/8})^{j-3}$. [`high_powers_bound`](Maass/PrimePowers.lean#L102) sums this majorant uniformly over the forms and [`per_form`](Maass/PrimePowers.lean#L141) derives the two-block formula. [`level_one`](Maass/LevelOne.lean#L355) and [`analytic_data`](Maass/LevelOne.lean#L323) connect this proof to [`harmonic_density`](Maass/Theorem12.lean#L292).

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

## The remaining strip estimate on paper

The following derivation of `StripBounds` still needs a Lean proof. It spells out the estimates on the shorter strip used here.

Write $B(z)=z^2 h(iz)/\sinh(\pi z)$ with its singularity at zero removed. The band condition gives $|h(iz)|\le\|H\|_1 e^{\pi|\Re z|/2}$ for the Fourier input $H$. For $|\Re z|\ge1$ the identity

$$
|\sinh(\pi z)|^2=\sinh^2(\pi\Re z)+\sin^2(\pi\Im z)
$$

gives a uniform exponential lower bound for the denominator. On $|\Im z|\le3/4$ this gives $|B(z)|\ll e^{-|\Re z|}$, extending the bound over the remaining compact set by continuity. Cauchy's estimates on circles of radius $1/4$ give the same decay for every fixed derivative on $|\Im z|\le1/2$. The zero of $B$ has order at least $2M+1$. Consequently $|B^{(j)}(z)|\ll |z|^{2M+1-j}$ on that smaller strip for $0\le j\le2M+1$.

In the original variable the extension is $TB(t/T)\tanh(\pi t)$. For $-15/32\le\Im t\le0$, the factor $\tanh(\pi t)$ is bounded. On either end of the strip it differs from its limiting sign by $O(e^{-2\pi|\Re t|})$, directly from the exponential formula. Cauchy's estimates with radius $1/64$ on a slightly larger strip give the same exponential decay for all its fixed positive derivatives. This proves the vertical end bound at each fixed $T$ and gives the $L^1$ estimate $O(T^2)$ by scaling.

Let $k=2M+2$. In the Leibniz expansion for the $k$th derivative, the term with all derivatives on $TB(t/T)$ has integral norm $O(T^{2-k})$. For every other term there are $j<k$ derivatives on that factor, giving

$$
T^{1-j}|B^{(j)}(t/T)|\ll T^{-2M}(1+|\Re t|)^{2M+1-j}.
$$

The derivative of $\tanh$ contributes exponential decay, so every term has integral norm $O(T^{-2M})$. Lower derivatives are integrable by the same estimates. The change of variables $t=\pi x$ and prefactor $2/\pi$ only change the constants.

## Checking the result

Run `lake build` from the repository root. The output of `#print axioms` identifies the logical dependencies of each proof. In particular, it leaves the hypotheses in the type of `harmonic_one_level`. The analytic constructions in the table still have to be supplied to obtain an unconditional result.
