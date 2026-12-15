# The harmonic one-level density

The target is [Alpoge–Miller, Theorem 1.2](https://arxiv.org/pdf/1301.5702v2#page=6), with the harmonic normalization on [page 4 of the review](review/Alpoge.pdf#page=4). The strongest checked result is [`Maass.Density.harmonic_density`](Maass/Theorem12.lean#L290). Its last argument, [`AnalyticData`](Maass/Theorem12.lean#L261), is still required. No proof in this repository constructs that argument for the actual spectrum.

## The statement

Write $F=\widehat\phi$, with $\phi(z)=\int_{\mathbb R}F(v)e^{2\pi ivz}\,dv$. The input is a smooth even $F$ whose closed support lies in $(-r,r)$, where $M\ge4$ and $r=2-2/(2M+1)$. Put $L=2\log T$. For a form $u$ with spectral parameter $t_u$ and first Fourier coefficient $a_1(u)$, take

$$
\omega_u=\frac{|a_1(u)|^2}{\cosh(\pi t_u)\|u\|_2^2},\qquad
W(v)=\frac{v\,\mathrm{Re}\,h(iv)}{\sinh(\pi v)},\qquad W(0)=0.
$$

Lean proves the following implication. If the data satisfy the analytic hypotheses below, then along $T=2n+1$,

$$
\frac{\displaystyle\sum_u \omega_u W(t_u/T)
 \sum_{\rho_u}\phi\!\left(\frac{L(\rho_u-1/2)}{2\pi i}\right)}
{\displaystyle\sum_u\omega_u W(t_u/T)}
\longrightarrow F(0)+\frac{\phi(0)}{2}.
$$

The [statistic](Maass/Density.lean#L588) evaluates the test at a complex argument. Neither the zeros $\rho_u$ nor the zeta zeros in the continuous term are required to lie on the critical line. The proof also gives [eventual nonvanishing of the denominator](Maass/Theorem12.lean#L277).

## Steps checked in Lean

### 1. The prime-square constant

[`first_mertens`](Maass/Mertens.lean#L154) proves $\sum_{p\le x}\log(p)/p=\log x+O(1)$ for $x\ge1$. Its inputs from mathlib include the von Mangoldt convolution identity and Chebyshev's upper bound for $\psi$. The proof compares the convolution sum to $\log(\lfloor x\rfloor!)$ and removes higher powers by a convergent geometric majorant.

For $0<b<r$ containing the support in $[-b,b]$, [partial summation and dominated convergence](Maass/Mertens.lean#L275) give

$$
\frac{1}{\log T}\sum_{p\le T^b}\frac{\log p}{p} F\!\left(\frac{\log p}{\log T}\right)
\longrightarrow \int_0^b F(x)\,dx = \frac{\phi(0)}2.
$$

[`square_correction`](Maass/Theorem12.lean#L13) identifies this exact expression with twice the constant block for $j=2$. This part needs no spectral hypotheses or prime number theorem.

### 2. The oscillatory term

The [transform](Maass/Theorem12.lean#L48) includes the factor $2/\pi^2$ from the paired Bessel integral. For $G_T$ satisfying [`Moments`](Maass/Kernel.lean#L21), [`oscillatory_bound`](Maass/Kernel.lean#L255) gives

$$
\left|\int_{\mathbb R}G_T(v)\cos(X\cosh v)\,dv\right|
\ll T^{1-2M}\left(X^{3/4}+X^M\right),\qquad X>0.
$$

The proof truncates $\cosh v-1$ outside $[-1,1]$, expands the cosine in the change of phase, then approximates each power of the truncated function by a polynomial in $v$. The signed moments eliminate the polynomial. The tail uses the smaller of the bound 2 and the Lipschitz bound $Xe^{|v|}$.

Together with $|S(1,n;c)|/c\ll c^{-3/8}$, this gives a [summable modulus bound](Maass/Density.lean#L223) with exponent $-9/8$. The two prime blocks have powers $1-2M+b(M+1)$ and $1-2M+bM$ of $T$. Both are strictly less than 2 throughout the required range.

### 3. The continuous spectrum

The objective is an estimate for the weighted sum over primes in Kuznetsov. [Liu and Qi, Remark A.2](https://arxiv.org/pdf/1908.06348v2#page=19) discuss the difficulty with an individual estimate. Here the sum goes inside the integral first.

[Two integrations by parts](Maass/Theorem12.lean#L98) bound the shifted test at signed displacement $d$ and real offset $a$ by

$$
(\|F\|_1+\|F''\|_1)\,\frac{T^{2b|d|}}{1+a^2}.
$$

From the [truncated zeta explicit formula](Maass/Theorem12.lean#L188) Lean bounds the poles and both translates of each zero. Integrating the two translates costs $2\pi$ per zero before the factor $T^{2b|d|}$. The [zero-counting argument](Maass/Density.lean#L151) splits $[1/2,1]$ into $N$ fixed bins. At a left endpoint $\sigma$ the exponent is bounded by

$$
\frac{3(1-\sigma)}{2-\sigma}+2b(\sigma-1/2)+\frac bN
\le \max(3/2,b)+\frac bN<2.
$$

Choose $N$ once for this $b$. This only requires zero counts at finitely many fixed thresholds. Any fixed power of $\log T$ is absorbed by the strict gap. [`prime_continuous`](Maass/Density.lean#L527) combines the integral and tail bounds to give $o(T^2)$. The prime-square integral uses the elementary bound 3 for its continuous coefficient.

### 4. Mass and conductor

[Dominated convergence](Maass/Density.lean#L671) gives the leading mass $\pi^{-2}T^2\int |v|W(v)\,dv$. The [log-weight estimate](Maass/Density.lean#L750) holds even for $t=0$. It bounds

$$
|W(t/T)|\left(1+|\log(1+t^2)-2\log T|\right)
\ll (1+(t/T)^2)^{-2}.
$$

The [averaging argument](Maass/Density.lean#L844) sums the per-form error against this majorant. It proves summability of the residual series and controls its sum by $O(T^2/\log T)$. The normalized numerator and denominator then have the required ratio.

## What remains outside Lean

The following are the prerequisites for applying the implication. They include work beyond invoking individual named theorems. The written argument on [pages 4–7](review/Alpoge.pdf#page=4) explains the proposed derivations.

| Formal input | Required mathematical construction or estimate |
|---|---|
| `Spectrum` and `Zeros` | Construct a complete level-one Hecke basis of both parities, its coefficients, spectral parameters and the nontrivial zeros of each completed $L$-function with multiplicity. Supply the list of zeta zeros through height $2T\log^2T$ with ordinates $\gamma$, signed displacements $d$ and reflected real parts $1/2+\lvert d\rvert$. The records alone only store data. |
| `admissible` | Derive continuity, nonnegativity, nontriviality and $\lvert W(v)\rvert\ll v^2/(1+v^2)^4$ from the nonzero Paley–Wiener weight, square root and vanishing order in the review. |
| `weyl` and `summable` | Prove a smoothed harmonic mass upper bound with weight $(1+(t/T)^2)^{-2}$ and absolute summability of each weighted Hecke trace. These follow on paper from a cumulative mass bound and fixed-index Hecke bounds. |
| `trace_identity` | Supply Kuznetsov for $n=1,p,p^2$, including the Fourier representation of the paired Bessel integral and convergence of the integral interchange. See [Liu–Qi (A.4)–(A.14)](https://arxiv.org/pdf/1908.06348v2#page=19) for the constants and [Streipel Section 2.1 and Lemma 12](https://arxiv.org/pdf/2202.01911#page=5) for the strip condition. |
| `weil` | Establish the indicated bound for the [concrete finite Kloosterman sum](Maass/Theorem12.lean#L41) using Weil's bound and the divisor estimate. |
| `fourier` | Prove that the concrete transform has zero moments through degree $2M$ and $\int \lvert G_T(v)\rvert \lvert v\rvert^{2M}e^{3\lvert v\rvert/4}\,dv\ll T^{1-2M}$. This requires Fourier inversion, differentiated weight estimates and the residue at the first pole during a contour shift. |
| `reciprocal` | Derive the two bounds in [`WeightControl`](Maass/Density.lean#L459) from exponential decay of $W$ and a reciprocal zeta bound on the 1-line. |
| `ingham` | Apply [Ingham's zero-density estimate](https://arxiv.org/pdf/2507.15184#page=1) to the reflected list. The extra log factors in Lean allow for the height cutoff. |
| `formulas`, zeta | Prove the shifted Guinand–Weil identity with error $O(\log^2 T)$ for $\lvert t\rvert\le T\log^2T$ after bounding the gamma term, prime powers and distant zeros. |
| `formulas`, Maass | Derive the [uniform per-form formula](Maass/Density.lean#L807) with both Hecke blocks and the prime-square correction, including convergence of the zero sum. This includes the gamma estimate, Hecke relations and control of powers $j\ge3$ using a bound such as Kim–Sarnak. |

### Matching the hypotheses to the written argument

Three details matter when filling in these inputs. The following explanations are mathematical arguments outside Lean.

* **Moments.** The formal Taylor polynomial goes through degree $2M$. The function $tW(t/T)\tanh(\pi t)$ vanishes to order at least $2M+2$, so Fourier inversion also kills the last two moments. For $|v|\le1$, integrate the bound $T^2(1+T|v|)^{-2M-2}$ against the absolute moment using $u=Tv$. For $|v|>1$, the pole term has size $O(T^{-2M}e^{-|v|})$, leaving integrable decay $e^{-|v|/4}$ after applying the exponential weight. The shifted contour term decays faster.
* **Zeta zeros.** With $U=T\log^2T$, the list includes both signs of the ordinate and uses reflection about the critical line for counting. This costs at most a constant factor. Ingham at height $2U$ adds at most two powers of $\log T$ to the five in the classical bound. Lean allows twelve. In the omitted tail $|\gamma|>2U$, each offset has size at least $|\gamma|/2$. Repeated integration by parts with four derivatives gives a total $O(T^b U^{-3}\log U)$ by dyadic summation with the classical $O(V\log V)$ zero count. The two derivatives used in Lean suffice for the retained list.
* **Weyl upper bound.** The proof of `mass_limit` uses neither the Weyl bound nor the per-form explicit formula. A positive interval $[a,d]$ for $W$ bounds the harmonic mass on $[aT,dT]$ by $O(T^2)$. Summing downwards at ratio $a/d$ and using local finiteness gives $O(1+V^2)$ up to height $V$. The smoothed upper bound follows by summing above $T$ on dyadic shells, with contributions $O(2^{-2j}T^2)$.

Run `lake build` from the repository root to check the modules. The output of `#print axioms` identifies the logical axioms Lean used to prove the implication. It cannot establish that `AnalyticData` holds for a particular family.
