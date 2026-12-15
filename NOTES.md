# What the formal counterexamples establish

The numbering follows [Alpöge and Miller, IMRN (2015), pp. 2678–2701](https://doi.org/10.1093/imrn/rnu012). The counterexamples concern steps in the proof of Theorem 1.3. The corrected harmonic average has the claimed density. The [comparison of versions](review/IMRN-comparison.pdf) identifies the corresponding statements in the earlier numbering used in the Lean comments.

## Lemma 3.6, (50), p. 2693

The [test weight](Maass.lean#L86) starts from a smooth even bump $b$ of integral one, supported in $[-1/32,1/32]$. With the paper's Fourier convention, let

$$
f=\widehat b,\qquad h(x)=x^8 f(x)^4,\qquad v(x)=x^4 f(x)^2.
$$

Lean checks that $f$ is real and even, $f(0)=1$, $v$ is a smooth even nonnegative square root of $h$, and the Fourier support of $h$ lies in $[-1/8,1/8]$. The [Band predicate](Maass.lean#L23) expresses Paley–Wiener membership by exhibiting a smooth compactly supported Fourier preimage. The proof uses convolution, differentiation and Fourier inversion. It checks the forward transform as well. This formulation stays on the Fourier side of the Paley–Wiener theorem.

[Estimate](Maass.lean#L440) allows the implied constant and the starting scale to depend on the chosen weight. Its negation rules out all such choices. The oscillatory sums are evaluated on the full signed grid. The two tildes on $g$ denote the function $q(x)=x^2\operatorname{sgn}(x)h(x)$. The derivatives in the code are actual iterated derivatives of $q$.

Fix $Y=1/6$ and $T=12n+1$. Each sampled argument $x=(\pi Y/T)\cos(\pi\alpha/T)$ is positive. For $j=2,3,4$ the proof gives $q^{(j)}(x)\ge c_j x^{10-j}$ near zero. On the $n$ indices $2n<\alpha\le 3n$, both sine and cosine of $\pi\alpha/T$ are at least $1/2$. The imaginary component of (2) and the real components of (3) and (4) have a fixed sign throughout the grid. Each selected term contributes at least a positive constant times $T^{-9}$, including its prefactor.

Consequently $T^9 |A_g^{(j)}|$ is unbounded for all three sums. At this fixed $Y$, every asserted bound would keep it bounded. This is sufficient to refute all three claims. The [numerical illustration](review/check.py) uses the same $Y=1/6$ and $T=12n+1$ with a concrete bump of the same support. It also checks the limiting Riemann sums.

## Lemma 3.7, (59), p. 2695

[Printed](Maass/Bessel.lean#L117) uses $t=2r$ and $R=\sqrt{t^2+x^2}$. The error is bounded by a constant times

$$
e^{\pi t/2} R^{-5/2} + e^{-\pi t/2}R^{-1/2}.
$$

The lemma says this holds for $x,r>0$. The formalization even allows a lower threshold on $t$. The proof tests the stated uniformity in $x$. It leaves open the behavior of alternate formulas restricted to large $x$.

For fixed $t>0$, send $x$ to zero from above. From the [defining series](Maass/Bessel.lean#L24) the modulus tends to $1/|\Gamma(1+it)|$. The coefficient formula, domination of the series near zero and Gamma reflection are all checked. Write $A(t)$ for this limiting modulus multiplied by $\sqrt{t}\exp(-\pi t/2)$. Then

$$
A(t)^2 = \frac{1-e^{-2\pi t}}{2\pi}.
$$

The formula under review would give $A(t)=|c_{14}|(1-1/(12t))+O(t^{-2})$. Its leading constant is forced to be $1/\sqrt{2\pi}$ in modulus. The term of order $1/t$ is then impossible. This proof avoids any assumed asymptotic for the Bessel function. The [manuscript](review/Alpoge.pdf#page=21) gives a separate argument along $x=r^6$.

## Proposition 3.3, (34), p. 2689

At $z=-ikT$ for odd $T$, the derivative of $\cosh(\pi z)\sinh(\pi z/T)$ equals $\pi/T$. [clockwise](Maass.lean#L589) computes the punctured limit after multiplying the integrand by $-2\pi i(z+ikT)$. For any remaining numerator factor $F$ continuous there, the answer is

$$
2iT^2 k^2 F(-ikT).
$$

The local calculation includes both signs in the denominator. Even at $k=1$, comparing $T=3$ and $T=5$ rules out a universal multiplier $c_2 T(-1)^k k^2$. Separately, [cancellable](Maass.lean#L252) exhibits an admissible weight vanishing at 1 by multiplying the previous weight by $(x^2-1)^4$. Thus the weight conditions do not guarantee nonvanishing of the numerator at every candidate pole after (18). The continuation of the quotient at such a point is outside this formal check.

### Why cancellation in the infinite sum cannot restore the error bound

Use the cosine integral for $J_{2n}$, denoted by [Laplace.J](Maass.lean#L640). For $a>0$, its Laplace transform is $K_n(a)/\pi$, where

$$
K_n(a)=\int_0^\pi \frac{a\cos(2n\theta)}{a^2+\sin^2\theta}\,d\theta.
$$

The checked recurrence is $K_{n+2}+K_n=(4a^2+2)K_{n+1}$. Boundedness removes the growing solution. Put $a=\sinh(D/T)$ and $q=e^{-2D/T}$ to get $K_n=q^nK_0$.

Choose any absolutely summable coefficients $b_k$ with $b_0\ne0$. They can be the sampled weights $(k+1)^2h(k+1)$ with or without the alternating signs. The Laplace transform of $\sum_{k\ge0} b_k J_{2T(k+1)}(X)$ equals

$$
\frac{K_0(a)}{\pi} u \sum_{k\ge0} b_k u^k,\qquad u=q^T=e^{-2D}.
$$

Choose $D$ large and fixed so that the power series is nonzero. The modulus of the transform is at least a positive constant times $1/T$. An error $O(Xe^{-cT})$ for all $X>0$ would give an upper bound $O(T^2 e^{-cT})$. The proof in [no_exp](Maass.lean#L877) includes the exchanges of integrals and sums.

The [incompatibility theorem](Maass.lean#L1278) treats the common first sum and the left side as arbitrary functions. It excludes every **nonzero** $c_2$. Setting $c_2=0$ would erase the entire second family. The local calculation refutes that value as a residue multiplier. A contour shift establishing the full integral identity, or a separate exclusion of the degenerate zero coefficient in that global identity, remains outside the formalization. The Laplace proof uses unrestricted $X$. It does not refute an exponential bound restricted to $X\le T$.

## Other checks and their limits

* [Equation (40)](Maass/Typo.lean) prints identical exponents in the two terms of the denominator. Subtraction gives zero. Lean checks the mismatch at $k=1,T=3$. The intended second exponent appears to have lost its minus sign.
* [Equation (43)](Maass.lean#L935) is tested after taking real parts, pairing $n$ with $-n$ using the integer reflection rule and grouping by positive order. Lean uses the ordinary integer Bessel series and passes the limit $X\downarrow0$ through the sums. The coefficient of $J_1$ doubles after pairing. The extra terms of order $2kT$ cannot affect the linear coefficient. The code starts with the regrouped expressions. It does not formalize the conversion from a complex sum over all integers.
* [Equation (47)](Maass.lean#L1186) omits $1/2!$ and $1/3!$. Fix the integration variable at 1. The cubic error appears at $\alpha=0$ and the quadratic error at $\alpha=2n+1$ with $T=12n+1$. Both exceed any fixed multiple of $(\pi/T)^4$ along this sequence.
* [Theorem 2.3](Maass.lean#L1098) bounds the weight using the imaginary coordinate on a horizontal strip. The allowed function $H=1$ makes the diagonal term nonintegrable. This is a problem with the printed hypotheses. The usual trace formula imposes decay in the real direction.
* [Equations (8), (9) and (24)](Maass.lean#L1121) have elementary checks of the Fourier variable, the change in hyperbolic cosine and the difference between $2/\log T$ and $2/\log(T^2)$. These checks alone do not prove a spectral mass divergence or refute an asymptotic equality with a remainder.
* [The prime split in (72)](Maass.lean#L1157) admits arbitrarily large odd $T$ and primes $p<T^2/(4\pi^2)$ with $4\pi\sqrt p>T$. Applying the small-argument estimate at $c=1$ therefore exceeds its stated range.
* [The saving in (29) used in (70)–(71)](Maass.lean#L1144) was questioned by [Liu and Qi, Remark A.2](https://arxiv.org/pdf/1908.06348v2#page=19). Lean rules out a uniform pointwise $O(p^{-1/2})$ bound for $2\cos(t\log p)$ by evaluating at $t=0$. The individual integral estimate remains unresolved here. [`prime_eisenstein`](Maass/PrimeMean.lean#L244) controls the full weighted sum over primes after integration.

The Bessel functions in these tests are defined in the representation used in each proof. The repository does not establish a general equivalence theorem between the integer integral, integer power series and imaginary-order series. No deduction in Lean switches between these definitions.

## Subsequent work

The [density proof](THEOREM12.md) uses the [review's](review/Alpoge.pdf) harmonic normalization $|a_1|^2/(\cosh(\pi t_u)\|u\|_2^2)$ in the standard Fourier expansion. The [proof](Maass/Unconditional.lean#L28) constructs the basis, the completed functions and their zero lists. It proves the level-one prime-power Kuznetsov identity and the per-form explicit formula, then uses the [direct prime estimate](Maass/PrimeMean.lean#L244). The one-level limit holds at real scales and along the odd integers. It does not settle the unweighted average on an orthonormal basis.
