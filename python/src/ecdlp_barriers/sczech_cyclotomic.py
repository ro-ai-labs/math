"""First two cyclotomic levels for the eight twists of Paper 08.

The computation uses only classical Manin symbols. In particular no analytic
value, approximation to a period or choice of overconvergent seed is an input.
The two components of a character value are its real and imaginary parts.
"""
from functools import lru_cache
from math import comb, gcd, lcm

from sympy import Matrix, eye, zeros

from .modular_tower import build_gamma0_schreier, kronecker_symbol
from .sczech_measures import _edges

INF = (1, 0)


def _plus_table(level):
    """Primitive even eigensymbol, normalized to be positive on {0,infinity}."""
    pts, idx, key, reps, *_ = build_gamma0_schreier(level)
    n = len(pts)
    rows = eye(n)

    def e(c, d):
        return rows.row(idx[key(c, d)])

    def path(a, c):
        return sum((s * e(*g[1]) for s, g in _edges(INF, (a, c))), zeros(1, n))

    a3 = {14: -2, 11: -1}[level]
    relations = []
    for c, d in pts:
        x = e(c, d)
        relations.extend([x + e(d, -c), x + e(d, d-c) + e(d-c, -c), x - e(-c, d)])
        (u, v), (r, s) = reps[c, d]
        t3 = path(3*u, r) - path(3*v, s)
        for j in range(3):
            t3 += path(u+j*r, 3*r) - path(v+j*s, 3*s)
        relations.append(t3 - a3*x)
    basis = Matrix.vstack(*relations).nullspace()
    if len(basis) != 1:
        raise ArithmeticError("The even eigenspace should be a line")
    z = basis[0]
    den = lcm(*(int(y.q) for y in z))
    v = [int(x*den) for x in z]
    if v[idx[key(0, 1)]] < 0:
        v = [-a for a in v]
    if gcd(*v) != 1 or v[idx[key(0, 1)]] != {14: 1, 11: 2}[level]:
        raise ArithmeticError("Nonprimitive or incorrectly normalized even symbol")
    return v, lambda c, d: v[idx[key(c, d)]]


def _coefficients(p, mass, D):
    """Return exact zeroth-moment tests and coefficients through degree two mod p."""
    f = abs(D) if D < 0 else 5
    def chi(a):
        if D < 0:
            return kronecker_symbol(D, a), 0
        return [(0, 0), (1, 0), (0, 1), (0, -1), (-1, 0)][a % 5]

    def sum_pair(m, plus, weight):
        re = im = 0
        for a in range(1, m):
            if gcd(a, m) == 1:
                x, y = chi(a)
                w = mass(plus, a, m)*weight(a)
                re += x*w
                im += y*w
        return [re, im]

    bs = sum_pair(f, False, lambda a: 1)
    if sum_pair(p*f, False, lambda a: 1) != [0, 0]:
        raise ArithmeticError("The branch through the trivial p-character should vanish")
    result = {"conductor": f, "birch_stevens": bs, "branches": []}
    index = (p-1)//2
    if p == 11 and D < 0:
        if sum_pair(p*f, True, lambda a: kronecker_symbol(a, p)) != [0, 0]:
            raise ArithmeticError("Nonzero central sum on quadratic tame branch")
    m = p*p*f
    inv_f = pow(f, -1, p*p)
    for k in range(p-1):
        poly = [[0, 0] for _ in range(3)]
        plus = k % 2 == 1
        for a in range(1, m):
            if gcd(a, m) != 1:
                continue
            x, y = chi(a)
            # log_p(a/f)/log_p(1+p) mod p is minus the Fermat quotient.
            t = -((pow(a*inv_f, p-1, p*p)-1)//p) % p
            w = mass(plus, a, m)*pow(a, k, p)
            for i, pair in enumerate(poly):
                v = w*comb(t, i)
                pair[0] = (pair[0] + x*v) % p
                pair[1] = (pair[1] + y*v) % p
        ell = 0
        if k == 0:
            ell = 2 if p == 11 and D < 0 else 1
        elif k == index and p == 11 and D < 0:
            ell = 1
        if any(a != [0, 0] for a in poly[:ell]) or poly[ell] == [0, 0]:
            raise ArithmeticError(f"Unexpected leading term at p={p}, D={D}, k={k}")
        result["branches"].append({"k": k, "order": ell, "leading_mod_p": poly[ell]})
    return result


def certify_cyclotomic_branches():
    """Compute all 64 branches in the table, with chi_4(2)=i."""
    from .overconvergent_sczech import build_paper07_manin_tables

    u14, u11, *_ = build_paper07_manin_tables()
    report = {}
    for p, level, odd, chars in [(7, 14, u14, (-3, -19, -59, -43)),
                                 (11, 11, u11, (-7, -8, -19, 5))]:
        plus_vec, even = _plus_table(level)

        @lru_cache(maxsize=None)
        def mass(plus, a, m):
            symbol = even if plus else odd
            return sum(s * symbol(*g[1]) for s, g in _edges(INF, (a, m)))

        rows = {}
        for D in chars:
            rows[str(D) if D < 0 else "quartic"] = _coefficients(p, mass, D)
        report[str(p)] = {"level": level, "plus_symbol": plus_vec, "twists": rows}
    return report


def certify_simple_complex_zeros():
    """Rigorous derivatives at the seven forced zeros using the eta products."""
    from math import isqrt, factorial
    from flint import arb, ctx
    from .modular_tower import _eta_product_coeffs

    proof = {}
    for level, ds, factors in [
        (14, (-43,), [(1, 1), (2, 1), (7, 1), (14, 1)]),
        (11, (-7, -8, -19, 77, 88, 209), [(1, 2), (11, 2)]),
    ]:
        with ctx.workprec(256):
            for D in ds:
                if gcd(D, level) == 1:
                    assert kronecker_symbol(D, -level) == -1
                    conductor = level * D**2
                else:
                    assert D > 0 and D % level == 0
                    conductor = D**2
                alpha = 2*arb.pi()/arb(conductor).sqrt()
                m = 7*(1 + isqrt(conductor-1))
                coeffs = _eta_product_coeffs(factors, m)
                derivative = arb(0)
                for n in range(1, m+1):
                    b = coeffs[n]*kronecker_symbol(D, n)
                    if b:
                        x = alpha*n
                        assert 0 < x < 47
                        y = arb(0)
                        for j in range(240, 0, -1):
                            y = (-x/j)*(y + arb(1)/j)
                        err = x**241/(factorial(241)*241)
                        integral = -arb.const_euler() - x.log() - y + arb(0, err.upper())
                        derivative += 2*b*integral/n
                tail = 4*(-alpha*(m+1)).exp() / (alpha*(m+1)*(1-(-alpha).exp()))
                derivative += arb(0, tail.upper())
                assert derivative > 0
                scaled = 10**12 * derivative
                lo = int(scaled.lower().floor().unique_fmpz())
                hi = int(scaled.upper().ceil().unique_fmpz())
                assert hi == lo+1
                proof[str(D)] = {"level": level, "terms": m, "derivative_times_10^12": [lo, hi]}
    return proof
