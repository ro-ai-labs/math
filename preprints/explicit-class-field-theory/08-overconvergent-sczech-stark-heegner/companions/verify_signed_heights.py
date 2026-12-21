"""Exact checks for signed powers and one-sided returns in the diversity companion.

The multiplicities below are test vectors. No polynomial realizing them
is assumed. Run with python3 -BO. No third-party packages are needed.
"""

from fractions import Fraction as F
from math import factorial


def require(condition, detail):
    if not condition:
        raise ArithmeticError(detail)


def partition(L, r):
    """Integer numerator list and the lower bound D^2 / D_(h+1) of Theorem 22."""
    D = [1]
    while D[-1] < 2**r:
        D.append(D[-1] * (1 + L * D[-1]))
    h = len(D) - 1
    require(h <= r - 2, ("short prefix", L, r))
    D.append(L * D[-1]**2)
    while len(D) < r:
        D.append(D[-1] * (1 + L * D[-1]))
    denom = L * D[-1]**2
    suffix = [denom // x - int(i > h) for i, x in enumerate(D)] + [0]
    j = tuple(a-b for a, b in zip(suffix, suffix[1:]))
    require(sum(j) == denom and min(j) > 0, ("partition", L, r))
    return j, D[-1]**2 // D[h+1]


def first_return(j, L, limit):
    """Check all *real* times from 1 to limit, including the last endpoint.

    In [q,q+1/L) the floors must sum to q. Their individual maxima
    occur simultaneously just before the right endpoint. If these
    suffice, the latest entrance to these maximal floors is the exact
    first return in this interval. At q=limit this also tests its window.
    """
    d = sum(j)
    for q in range(1, limit+1):
        highest = [((q*L+1)*v-1)//(d*L) for v in j]
        if sum(highest) < q:
            continue
        require(sum(highest) == q, "floor sum exceeds time")
        t = max(F(a*d, v) for a, v in zip(highest, j))
        require(q <= t < q + F(1, L), ("window", q, t))
        require(sum(t*v/d % 1 for v in j) < F(1, L), "false return")
        return t
    return None


def signed(j, r, ell=None):
    """Replay the choice of a and e, with or without invisible coordinates."""
    Q = 8*r
    invisible = [v for v in j if ell and v % ell == 0]
    e = ell if invisible else max(j)
    free = [v for v in j if not (ell and v % ell == 0)]
    if not invisible:
        free.remove(e)
    require(len(free) <= r and e >= Q**(len(free)+1), ("degree", e))
    # Enumerate boxes. Any collision gives the needed multiplier.
    seen = {}
    for k in range(Q**len(free)+1):
        key = tuple(((k*v % e)*Q)//e for v in free)
        if key in seen:
            a = k-seen[key]
            break
        seen[key] = k
    else:
        raise ArithmeticError("missing collision")
    ks = [round(F(a*v, e)) for v in j]
    errors = tuple(F(a*v, e)-u for v, u in zip(j, ks))
    require(a*Q <= e and max(ks) > 0, "multiplier or empty ideal")
    require(all(abs(u)*Q < 1 for u in errors), "approximation")
    require(all(v >= Q//2 for v, k in zip(j, ks) if k), "contact")
    require(all(not u for v, u in zip(j, errors) if v in invisible),
            "invisible prime rounded inexactly")
    # Positive and negative valuations are the numerator and denominator.
    for sign in (-1, 1):
        require(sum(max(sign*u, 0) for u in errors) < F(1, 6), "sign budget")
    return a, e, errors


def examples():
    # The finite windows cover 17 entire real intervals, including the
    # single perturbed suffix step in the divisibility induction.
    cases = [(1, 5)] + [(L, 4) for L in range(2, 5)] + [(L, 3) for L in range(7, 20)]
    for L, r in cases:
        j, lower = partition(L, r)
        require(first_return(j, L, lower-1) is None, ("early return", L, r))
    j, lower = partition(16, 3)
    require(j == (321978368, 20049665, 73983) and lower == 4624, "example")
    t = first_return(j, 16, 4641)
    require(t == F(93051748352, 20049665), "exact first real return")
    a, e, errors = signed(j, 3)
    require(a*sum(j) == 17*e and sum(map(abs, errors)) == F(73983, 10061824),
            ("signed example", a, errors))
    require(sum(x % 1 for x in errors) == 1, "one-sided counterexample")
    # Controls exercise an exact endpoint, a single-coordinate box, a
    # completely invisible list and a mixture of exact and inexact orders.
    require(first_return((1, 1), 2, 1) is None, "strict endpoint")
    require(first_return((1, 1), 2, 2) == 2, "integral return")
    for r in (3, 4, 5):
        e = (8*r)**(r+1)
        signed((e,), r)
        signed((e, 2*e), r, e)
        signed((e, e-1, e//3+1), r, e)
        signed((e-1, e//4, 1), r, e)
    print(f"{len(cases)} continuous lower bounds. First return {t}, signed time 17.")


def thresholds():
    require(2*3*24**3 == 82944 > 2**16 and 2*4*32**4 == 2**23, "degrees")
    require(F(6, 20**2) < (F(3, 4)-F(5, 8))**2, "sum of thresholds")
    # Positive partial sums suffice for exp(256/20)>65537 and exp(1)<3
    # follows by a geometric majorant for the tail starting at 1/3!.
    require(sum(F(256, 20)**i/factorial(i) for i in range(16)) > 65537, "log base")
    require(F(5, 2)+F(1, 6)/(1-F(1, 4)) < 3, "factorial ratio")
    for h in range(1, 129):
        require((h+1)**h <= 3**h * factorial(h), ("factorial", h))
        # Verify the rectangular determinant ratio after taking h-th powers.
        for e in (24**3, 24**4, 2**23):
            d = 2**16
            cost = (h+1)**h * F(e, 6*d)**(h-1) / (factorial(h)*e**(h-1))
            require(cost <= F(6*d, (2*d)**h), ("box", e, h))
    print("Signed determinant powers, factorial bounds and logarithm base passed.")


if __name__ == "__main__":
    thresholds()
    examples()
