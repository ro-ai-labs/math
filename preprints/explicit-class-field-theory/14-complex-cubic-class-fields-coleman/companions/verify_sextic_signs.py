#!/usr/bin/env python3
"""Check the auxiliary signs at norm 19 by direct elliptic gamma series.

Run with python3 -BO verify_sextic_signs.py (python-flint).
Add --also-11 for the independent discriminant -31 specialization.

Here J(j) is the unsquared smoothed product for the prime conductor,
evaluated at j/m. We test every nonzero label and the zero-label
normalization. No eta multiplier, algebraic special value or Fourier
reduction of the gamma labels is used to evaluate J. The enclosures
exclude the opposite sign. Exact equality needs the proof in the text.
"""

import argparse
from flint import acb, arb, ctx


def require(condition, label):
    if not condition:
        raise ArithmeticError(label)


# Each triple lists (prime norm, residue of the generator of the field,
# coefficients of a positive generator b of the auxiliary ideal).
CASES_19 = (
    (5, 2, (2, -1, 0)),
    (7, 5, (2, 1, 0)),
    (23, 3, (3, -1, 0)),
    (23, 10, (-1, 0, 3)),
)
CASES_11 = (
    (13, 6, (3, 1, 3)),
    (17, 6, (2, -1, 2)),
    (31, 17, (3, -2, 0)),
    (31, 28, (3, 1, 0)),
)
ONE = (1, 0, 0)
X = (0, 1, 0)


def evaluate(v, x):
    return v[0] + x * (v[1] + x * v[2])


def mul(u, v, lin):
    # X^3 = 1 + lin*X, lin=1 for beta and lin=-1 for theta.
    a, b, c = u
    x, y, z = v
    t, s = b*z + c*y, c*z
    return (a*x + t, a*y + b*x + lin*t + s, a*z + b*y + c*x + lin*s)


def det(u, v, w):
    a, b, c = u
    x, y, z = v
    l, m, n = w
    return a*(y*n - z*m) - b*(x*n - z*l) + c*(x*m - y*l)


def coords(basis, v):
    u, w, z = basis
    d = det(u, w, z)
    nums = (det(v, w, z), det(u, v, z), det(u, w, v))
    require(d != 0 and all(x % d == 0 for x in nums), "lattice membership")
    return tuple(x // d for x in nums)


def legendre(x, p):
    z = pow(x, (p-1)//2, p)
    require(z in (1, p-1), "nonzero Legendre argument")
    return 1 if z == 1 else -1


def field(m, lin, conductor_root):
    # lambda = beta^(-9) or theta^5. Its cubic is
    # lambda^3 + c lambda^2 + d lambda - 1 = 0, with c+d=m.
    lam = (-3 if m == 19 else -1, 1, 1)
    c = 7 if m == 19 else 5
    d = m-c
    inv = tuple(z + c*y + d*x for x, y, z in zip(ONE, lam, mul(lam, lam, lin)))
    require(mul(lam, inv, lin) == ONE, "lambda inverse")
    u = ONE
    for _ in range(9 if m == 19 else 5):
        u = mul(u, X, lin)
    require(u == (inv if m == 19 else lam), "unit power")
    # Divide the basis (1,T,S) of M by T. These three integral
    # columns (1/T,1,1/lambda) must form a basis of the maximal order.
    tinv = tuple(-(c+1)*x-y-z for x, y, z in zip(ONE, lam, inv))
    lm1 = tuple(y-x for x, y in zip(ONE, lam))
    require(mul(lm1, tinv, lin) == (m, 0, 0), "T inverse")
    basis = (tinv, ONE, inv)
    require(det(*basis) == -lin, "orientation of M/T")
    require((conductor_root**3 - lin*conductor_root - 1) % m == 0
            and evaluate(lam, conductor_root) % m == 1, "conductor prime")

    # Enclose the real root by exact dyadic bisection. The cubic is
    # increasing on [1,2] for beta and [0,1] for theta.
    scale = 1 << (ctx.prec-8)
    lo = scale if lin == 1 else 0
    hi = lo + scale
    while hi-lo > 1:
        mid = (lo+hi)//2
        if mid**3 < (lin*mid + scale)*scale**2:
            lo = mid
        else:
            hi = mid
    r = arb(lo+hi, hi-lo)/(2*scale)
    require(r.lower()**3-lin*r.lower() < 1 < r.upper()**3-lin*r.upper(),
            "strict root bracket")
    x = acb(-r/2, -lin*(1/r-r**2/4).sqrt())
    value = evaluate(lam, x)
    T = (value-1)/m
    S = T/value
    require(T.imag > S.imag > 0, "upper periods")
    return basis, lam, value, T, S


def edge(m, lin, conductor_root, basis, lam, p, root, b):
    # Coordinates of b acting on M, computed on M/T in the power basis.
    require((root**3-lin*root-1) % p == 0 and evaluate(b, root) % p == 0,
            "auxiliary prime")
    action = tuple(coords(basis, mul(b, v, lin)) for v in basis)
    require(det(*action) == p, "positive generator of prime norm")
    bm = evaluate(b, conductor_root) % m
    lp = evaluate(lam, root) % p
    i = (lp-1)*pow(m, -1, p) % p
    l = (pow(lp, -1, p)-1)*pow(m, -1, p) % p

    # For C=A o b the lower basis is ((i-T)/b,(l+S)/b,p/b).
    # Verify the full basis and read the shift 1/m in it.
    lower = tuple(coords(action, v) for v in ((i, -1, 0), (l, 0, 1), (p, 0, 0)))
    require(det(*lower) == -1, "oriented lower basis")
    x, y, z = coords(lower, ONE)
    require(x % m == y % m == 0 and p*z % m == bm, "lower wall shift")
    # Transport b^{-1}M by b. The upper basis becomes (-T,S,1).
    x, y, h = coords(((0, -1, 0), (0, 0, 1), ONE), action[0])
    require(x % m == y % m == 0 and h % m == bm, "upper wall shift")
    sign = legendre(root, p)
    require(sign == legendre(lp, p), "odd unit power")
    return i, l, z % m, h % m, sign


def gamma_logs(t, s, m, scale):
    """Enclose all log Gamma(t+j/m;t,s) on the open-strip branch."""
    q = (2*t).exp_pi_i()
    p = (2*s).exp_pi_i()
    rate = arb(4 if m == 19 else 30)/1000
    rho = (-rate/scale).exp()
    require(abs(q) < rho and abs(p) < rho, "nome bounds")
    N = (27000 if m == 19 else 3600)*scale
    # Each numerator is bounded by 2*rho^n. From n=N+1
    # both denominator factors are at least 1-rho^(N+1).
    tail = 2*rho**(N+1)/((N+1)*(1-rho)*(1-rho**(N+1))**2)
    require(tail < arb("1e-48"), "absolute logarithm tail")
    coeff = [acb(0) for _ in range(m)]
    # Restart the powers regularly to prevent interval wrapping.
    for begin in range(1, N+1, 32):
        u, v = q**begin, p**begin
        for n in range(begin, min(begin+32, N+1)):
            factor = 1/(n*(1-u)*(1-v))
            coeff[n % m] += u*factor
            coeff[-n % m] -= v*factor
            u *= q
            v *= p
    roots = [(2*acb(j)/m).exp_pi_i() for j in range(m)]
    pad = acb(arb(0, tail), arb(0, tail))
    return [sum(c*roots[j*k % m] for k, c in enumerate(coeff)) + pad
            for j in range(m)]


def verify(m, cases):
    lin, conductor_root, turn = (1, 6, 12) if m == 19 else (-1, -2, 2)
    basis, lam, value, T, S = field(m, lin, conductor_root)
    base = gamma_logs(T, S, m, 1)
    # V=A_-/A_+ at norm 19 and V of cubic_gamma_value at norm 11.
    log_v = base[-1]-base[1]+acb(0, 2*arb.pi()*turn/m)
    tol = arb("1e-40")
    for p, root, b in cases:
        i, l, z, h, sign = edge(m, lin, conductor_root, basis, lam, p, root, b)
        lower = gamma_logs((T-i)/p, (S+l)/p, m, p)
        worst = arb(0)
        for j in range(m):
            # Unsquared smoothed product on the good edge C,gC.
            raw_log = p*lower[j*z % m]-base[j*h % m]
            if j:
                exponent = legendre(j, m)*((legendre(h, m)-p)//2)
                ratio = (raw_log-exponent*log_v).exp()
            else:
                ratio = raw_log.exp()/value**((p-1)//2)
            err = abs(ratio-sign)
            require(ratio.is_finite() and ratio.contains(sign) and err < tol
                    and not ratio.contains(-sign), (m, p, root, j, ratio))
            worst = max(worst, err.upper())
        print(f"m={m}, p={p}, residue={root}, sign={sign:+}, "
              f"labels 0..{m-1}, maximum error bound {worst.str(6)}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--also-11", action="store_true", help="include norm 11")
    args = parser.parse_args()
    ctx.prec = 256
    verify(19, CASES_19)
    if args.also_11:
        verify(11, CASES_11)


if __name__ == "__main__":
    main()
