#!/usr/bin/env python3
"""The first three stages over the discriminant -31 cubic, python-flint 0.9.0."""
from fractions import Fraction
from itertools import product

from flint import acb, acb_mat, arb, ctx, fmpz_poly


def check(ok, *where):
    if not ok:
        raise ArithmeticError(where)


ORDERS = (3, 3, 2)
G = list(product(*(range(n) for n in ORDERS)))
ZERO = G[0]
PRECISIONS = (0, 28, 40, 48)


def sub(x, y):
    return tuple((a-b) % n for a, b, n in zip(x, y, ORDERS))


def stage(a):
    return max([0] + [j for j, k in enumerate(a, 1) if k])


def conductor(a):
    return 9 if a[0] or a[1] else (3 if a[2] else 1)


def flatten(u, n, N):
    t = 1-u
    check(abs(t) < arb(1)/2, "input")
    c = Fraction(1)
    f = acb(1)
    for k in range(1, N+1):
        c *= Fraction(1+(k-1)*n, k*n)
        f += t**k * c.numerator / c.denominator
    h = u * f**n
    check(abs(h-1) < arb(2)**(-N-1), "binomial bound", n, N)
    return (h.log()/n).exp()


def cubic(u, v, N):
    a, b = flatten(u, 3, N), flatten(v, 3, N)
    return [acb(1), a*b*b, a*a*b]


def subgroups():
    groups = {frozenset({ZERO})}
    for g in G:
        groups |= {frozenset(sub(h, tuple(i*x for x in g)) for h in H for i in range(6))
                   for H in groups}
    check(len(groups) == 12, "subgroups")
    return groups


def main():
    ctx.prec = 768
    theta, = [z for z, m in fmpz_poly([-1, 1, 0, 1]).complex_roots() if z.imag > 0]
    zeta = acb(-1, arb(3).sqrt()) / 2

    def first(z):
        k = (250+46*theta+146*theta**2+(33+20*theta+4*theta**2)*z)/81
        return (theta**2-theta*z**2) * k**3

    def second(z):
        return z*((1-2*z)/3)**3

    def chi(a, g):
        return zeta**((a[0]*g[0]+a[1]*g[1]) % 3) * (-1)**(a[2]*g[2])

    u = -3*((1+2*theta)/4)**2
    raw = {ZERO: acb(1)}
    damped = dict(raw)
    for j in range(1, 4):
        N = 16+4*j+4*sum((n-1).bit_length() for n in ORDERS[:j])
        check(N == PRECISIONS[j], "stage", j)
        B = [cubic(first(zeta), first(zeta**2), N)]
        if j >= 2:
            B.append(cubic(second(zeta), second(zeta**2), N))
        if j == 3:
            B.append([acb(1), flatten(u, 2, N)])
        for a in G:
            if stage(a) != j:
                continue
            b = acb(1)
            for i, t in enumerate(B):
                b *= t[a[i]]
            raw[a] = b
            damped[a] = b / ((2 if a[2] else 3)**N)
        check(sum(abs(raw[a]-1) for a in raw if stage(a) == j) < arb(2)**(-10-j),
              "stage error", j)
    check(len(raw) == 18 and all(z.real > abs(z.imag) for z in damped.values()), "half plane")

    # Test the truncated series on 18 integers. Only for divisors of 9 do we
    # identify it with the entire infinite construction here.
    root = (acb(0, 2*arb.pi()/9)).exp()
    for m in range(1, 19):
        H = acb(0)
        for b in (1, 3, 9):
            S = sum(root**(k*m*(9//b)) for k in range(-(b//2), b//2+1))/b
            check(S.contains(int(m % b == 0)), "indicator", m, b)
            H += S*sum(damped[a] for a in G if conductor(a) == b)
        classes = [a for a in G if m % conductor(a) == 0]
        check(H.overlaps(sum(damped[a] for a in classes)), "sample", m)
        if m == 9:
            check(arb(119399)/10**18 < abs(H-1) < arb(119400)/10**18, "sample radius")
        if m in (1, 3, 9):
            print("m", m, "degree", len(classes), "H", H.str(50))

    groups = subgroups()
    for M in (raw, damped):
        orbit = {g: sum(M[a]*chi(a, g) for a in G)/18 for g in G}
        check(sum(orbit.values()).contains(1), "trace")
        check(all(abs(orbit[g]-orbit[k]) > 0 for g in G for k in G if g != k),
              "separate conjugates")
        for a in G:
            inv = sum(orbit[g]*chi(a, g).conjugate() for g in G)
            check(inv.overlaps(M[a]), "Fourier", a)
        for H in groups:
            mat = acb_mat([[orbit[sub(g, h)] for g in H] for h in H])
            check(abs(mat.det()) > 0, "subgroup determinant", H)
            dual = [a for a in G if all((2*(a[0]*g[0]+a[1]*g[1])+3*a[2]*g[2]) % 6 == 0
                                         for g in H)]
            check(len(H)*len(dual) == 18, "annihilator", H)
            for g in G:
                trace = sum(orbit[sub(g, h)] for h in H)
                projected = sum(M[a]*chi(a, g) for a in dual)/len(dual)
                check(trace.overlaps(projected), "trace projection", H, g)
    print("PASS 3 stages, 18 truncated samples (exact levels 1,3,9), both 18-element orbits, 24 subgroup determinants")


if __name__ == "__main__":
    main()
