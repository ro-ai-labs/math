"""Bounds on the fractional loss of odd characters at every period m >= 6.

Uses only the Python standard library. The large-period inequalities
outside the finite prime sum are proved in period_five_units.tex.
"""
from fractions import Fraction
from math import isqrt


def require(condition, label):
    if not condition:
        raise ArithmeticError(label)


def norm(k):
    """Norm of beta**k - 1 via the two power traces."""
    u, v = [3, 0, 2], [3, -1, 1]
    for _ in range(3, k+1):
        u.append(u[-3]+u[-2])
        v.append(v[-3]-v[-1])
    return u[k]-v[k]


def prime(p):
    return p > 1 and all(p % j for j in range(2, isqrt(p)+1))


def prime_norms(bound):
    """With multiplicity, once for each prime ideal of the cubic field."""
    for p in range(2, bound+1):
        if not prime(p):
            continue
        roots = sum((x**3-x-1) % p == 0 for x in range(p))
        if not roots and p**3 <= bound:
            yield p**3
        if roots == 1 and p**2 <= bound:
            yield p**2
        for _ in range(roots):
            yield p


def bound(m, w, norms):
    d = 9*m
    X = norm(d)//w
    t, z = 0, X
    while z >= 1000:
        t += 1
        z //= 1000
    b = isqrt(13**m)+1
    require(X > 4*b and norm(d) % w == 0, "unit order")
    total = Fraction(t, 1000)
    for q in norms:
        if X % q:
            continue
        s = 1
        while 8*b*q**(s+1) < X:
            s += 1
        total += Fraction(1, (q-1)*min(q, s))
    # Two distinct components cannot give the same proper order j.
    total += sum(Fraction(2*d*norm(j), j*X) for j in range(1, d) if d % j == 0)
    return total


def main():
    norms = list(prime_norms(1000))
    total = sum(Fraction(q.bit_length(), q-1) for q in norms)
    require(total < 9, "logarithmic prime sum")
    print("PASS sum of bit lengths divided by q-1 below nine")
    for w in (1, 19):
        worst = max((bound(m, w, norms), m) for m in range(6, 64))
        require(worst[0] < Fraction(1, 4), ("upper bound", w, worst))
        print("PASS divisor", w, "worst period", worst[1], "bound", worst[0])


if __name__ == "__main__":
    main()
