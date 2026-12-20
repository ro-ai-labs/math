"""Exact Fourier differences using the rank-three recurrence in Z[beta,X][C19].

Run with python3 -BO verify_cyclic_differences.py in the companion directory.
"""
from verify_sextic_elimination import (
    ZERO, ONE, L, TRACE, check, determinant, evaluate, h, lam, add, sub, mul,
    qadd, qsub, qmul, qp, scale,
)


J = range(19)
O, I = (ZERO, ZERO), (ONE, ZERO)
DELTA = (sub(L, ONE), ZERO)
# 19/(lambda-1)
INV = (scale(-1, add(add(lam(2), scale(8, L)), scale(20, ONE))), ZERO)


def monomial(ab):
    a, b = ab
    return evaluate({b: lam(a)})


def times(k, z):
    return scale(k, z[0]), scale(k, z[1])


def divide(z, k):
    check(all(i % k == 0 for row in z for i in row), ("nonintegral quotient", z, k))
    return tuple(tuple(i//k for i in row) for row in z)


def convolution(u, v):
    out = [O]*19
    for i, a in enumerate(u):
        if a != O:
            for j, b in enumerate(v):
                if b != O:
                    out[(i+j) % 19] = qadd(out[(i+j) % 19], qmul(a, b))
    return out


def coefficients(A, upper):
    # Recurrence for the normalized phase only. Keep the factor
    # (lambda-1)^n until the character differences have been taken.
    a = [monomial(h(A, i)) for i in J]
    D = monomial(determinant(A))
    b = [qmul(qmul(DELTA, D), monomial(h(tuple(-j for j in A), i))) for i in J]
    c = qmul(qp(DELTA, 3), qmul(D, (lam(-1), ZERO)))
    p0 = [times(3, I)]+[O]*18
    p1 = a
    p2 = [qsub(v, times(2, w)) for v, w in zip(convolution(a, a), b)]
    yield a, p1
    yield a, p2
    for _ in range(3, upper+1):
        p3 = [qadd(qsub(v, w), qmul(c, t))
              for v, w, t in zip(convolution(a, p2), convolution(b, p1), p0)]
        p0, p1, p2 = p1, p2, p3
        yield a, p3


def differences(A, upper):
    for n, (a, v) in enumerate(coefficients(A, upper), 1):
        if n % 19 == 0:
            continue
        multiplier = qmul((sub(lam(n), ONE), ZERO), qp(INV, n))
        total = qmul(multiplier, qsub(v[0], v[3*n % 19]))
        yield n, qsub(divide(total, 19**n), qsub(qp(a[0], n), qp(a[3], n)))


def norm(b):
    a, b, c = b
    return (a*((a+c)**2-b*(b+c))-c*(b*(a+c)-c*(b+c))
            + b*(b*b-c*(a+c)))


def auxiliary_primes():
    p = 48661
    check(all(p % d for d in range(2, 222)), "prime norm")
    check((26**3-26-1) % 109 == 0 and (26**2+26-3) % 109 == 45, "cubic prime")
    check(pow(26, 27, 109) == 1 and pow(26, 9, 109) != 1, "unit order")
    check(norm(add(add(ONE, L), lam(2))) == 109, "norm of C3")
    for s, b in enumerate(((24, 37, -20), (2, -33, 34)), 1):
        a, c, d = b
        check(norm(b) == p, "norm")
        check((a+6*c+36*d) % 19 == s and (a+26*c+26**2*d) % 109 == 1, "residues")
    check(pow(2, 9, 19) == 18 and pow(2, 6, 19) != 1, "primitive root")
    for j in (0, 3):
        F = [0]*19
        for m in (1, 1, -2):
            F[(j+m) % 19] += 1
            F[(j-m) % 19] -= 1
        G = [0]*19
        for i in range(1, 18):
            r = pow(2, i, 19)
            G[r] = G[10*r % 19]+F[r]
        G[0] = -sum(G)
        check([G[r]-G[10*r % 19] for r in J] == F, "table difference")
        check(sum(G) == 0 and all(sum(G[r]*r**k for r in J) % 19 == 0
                                   for k in (1, 2)), "table moments")
        print("j =", j, "smoothing exponents", G)


def main():
    auxiliary_primes()
    W = {}
    check(qmul(INV, DELTA) == times(19, I), "denominator")
    a = (1, 1, -2)
    b = tuple(-m for m in a)
    for (n, v), (m, w) in zip(differences(a, 35), differences(b, 35)):
        conj = add(v[0], mul(v[1], TRACE)), scale(-1, v[1])
        check(n == m and w == conj and (v == w) == (n == 1), ("conjugation", n))
        correction = v
        for d, witt in W.items():
            if n % d == 0:
                correction = qsub(correction, times(d, qp(witt, n//d)))
        W[n] = divide(correction, n)
        check((W[n][1] == ZERO) == (n == 1), ("Witt coefficient", n))
        if n == 4:
            z = (tuple(i % 4 for i in v[0]), tuple(i % 4 for i in v[1]))
            check(z == ((2, 0, 2), ZERO), ("composite counterexample", z))
        if n > 1 and all(n % d for d in range(2, n)):
            reduced = divide(v, n)
            check(reduced == W[n], ("prime", n))
            if n == 3:
                check(reduced == ((-5, -15, 21), (-34, -11, 24)), "example")
            if n in (3, 5):
                print("Prime", n, "orbit sum", reduced)
    print("PASS integral coefficients, conjugates, Witt and prime orbit sums through n=35 (19 excluded)")


if __name__ == "__main__":
    main()
