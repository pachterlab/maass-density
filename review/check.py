"""Numerical checks for the review. Requires mpmath (tested on 1.3.0).
Run python3 check.py from this directory. No files or network needed.
Numerical evidence supplements the analytic arguments in Alpoge.pdf.
"""
import math
from mpmath import mp

mp.dps = 50
Y = mp.mpf(1) / 6


def moment(j):
    # b(u) proportional to exp(-1/(1-(32u)^2)), even, |u| < 1/32.
    def f(w):
        if w == 1:
            return mp.zero
        return (w/32)**(2*j) * mp.exp(-1/(1-w*w))
    return mp.quad(f, [0, mp.mpf("0.8"), 1])


def coefficients(n):
    # Taylor approximation for x^2 g(x)=x^10 b_hat(x)^4 on x>0.
    # Largest argument in the sums below is pi/(6*13) < 0.041.
    norm = moment(0)
    c = [(-1)**j * (2*mp.pi)**(2*j) * moment(j) /
         (math.factorial(2*j)*norm) for j in range(n)]
    for _ in range(2):
        c = [sum(c[k]*c[j-k] for k in range(j+1)) for j in range(n)]
    return c


def derivative(c, x, d):
    return sum(a * math.prod(range(11+2*j-d, 11+2*j)) * x**(10+2*j-d)
               for j, a in enumerate(c))


def scaled_sums(T, c):
    out = [mp.mpc(0) for _ in range(3)]
    for j in range(-(T//2), T//2+1):
        t = mp.pi*j/T
        s, z = mp.sin(t), mp.cos(t)
        x = mp.pi*Y*z/T
        phase = mp.expj(2*mp.pi*Y*s)
        out[0] += phase*s*derivative(c, x, 2)*Y/T
        out[1] += phase*z*derivative(c, x, 3)*Y/T**2
        out[2] += phase*s*s*derivative(c, x, 4)*Y**2/T**3
    return [abs(a)*T**8 for a in out]


def limits():
    def integrand(u, i):
        a = mp.pi*u
        s, z = mp.sin(a), mp.cos(a)
        return mp.expj(2*mp.pi*Y*s) * (s*z**8, z**8, s*s*z**6)[i]
    constants = (90*Y*(mp.pi*Y)**8, 720*Y*(mp.pi*Y)**7,
                 5040*Y**2*(mp.pi*Y)**6)
    return [k*abs(mp.quad(lambda u: integrand(u,i), [-.5,.5]))
            for i,k in enumerate(constants)]


def asymptotic(r):
    x = mp.mpf(r)**6
    phase = mp.sqrt(4*r*r+x*x) - 2*r*mp.asinh(2*r/x)
    leading = (mp.exp(mp.pi*r + mp.j*(phase-mp.pi/4)) /
               (mp.sqrt(2*mp.pi)*(4*r*r+x*x)**mp.mpf(".25")))
    return x*(mp.besselj(2j*r,x)/leading-1)


if __name__ == "__main__":
    c = coefficients(12)
    print("Lemma 3.6, Y=1/6. T^8 times absolute values for (2), (3), (4)")
    expected = limits()
    for T in (13,25,49,97,193):
        row = scaled_sums(T,c)
        print(f"{T:>5}", *(mp.nstr(x,12) for x in row))
        if T == 13:
            assert max(abs(x-y) for x,y in zip(row,scaled_sums(T,c[:8]))) < mp.mpf("1e-25")
    print("limit", *(mp.nstr(x,12) for x in expected))
    assert all(abs(a/b-1)<mp.mpf("1e-6") for a,b in zip(row,expected))
    print("Lemma 3.7, x=r^6. x times relative correction")
    for r in (5,10,20,40,80):
        a = asymptotic(r)
        print(r, mp.nstr(a,15))
    assert abs(a+mp.j/8) < mp.mpf("1e-11")
    print("Proposition 3.3, turning point. (2T)^(1/3) J_(2T)(2T)")
    for T in (21,81,161,321):
        a = mp.root(2*T,3)*mp.besselj(2*T,2*T)
        print(T, mp.nstr(a,12))
    expected = mp.root(2,3)*mp.airyai(0)
    print("limit",mp.nstr(expected,12))
    assert abs(a-expected) < mp.mpf("1e-4")

    # The figure source uses Mathematica's default Fourier transform.
    a,b = 1,-100
    for k in range(2,31):
        a,b = b,(2*k-102)*b-(k-1)*(k-2)*a
    assert b < 0
    print("Figure 1, D_30 =", b)
    v = mp.mpf(290)/101
    def scaled_b(t):
        if abs(t) >= mp.mpf(".1"):
            return 0
        return mp.exp(100-1/(mp.mpf(".01")-t*t))
    def transform(freq):
        return 2*mp.exp(-100)*mp.quad(
            lambda t: scaled_b(t)*mp.cosh(freq*t), [0,mp.mpf(".03"),mp.mpf(".1")])
    prefactor = v**9/mp.sinh(mp.pi*v)
    plotted = mp.mpf("1e46")*prefactor*transform(v)/mp.sqrt(2*mp.pi)
    print("Figure 1, scaled value at 290", mp.nstr(plotted,14))
    print("Figure 1, caption with article convention", mp.nstr(prefactor*transform(2*mp.pi*v),14))
    assert 8.37 < plotted < 8.39
