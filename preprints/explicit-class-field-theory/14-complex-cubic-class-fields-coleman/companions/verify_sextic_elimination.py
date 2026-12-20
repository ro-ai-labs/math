"""Exact elimination for the conductor 19 and 133 gamma values.

Triples represent Z[beta], pairs of triples represent the quadratic
algebra with X^2 = (2 beta^2 - 2 beta - 1) X - lambda.  No imports
outside the Python standard library are needed.
"""

from collections import defaultdict
from itertools import combinations


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


def chi(j):
    return 0 if j % 19 == 0 else (1 if pow(j, 9, 19) == 1 else -1)


def e(j):
    # Exponents of lambda and X in E_j after removing zeta^p(j).
    return {0: (0, 0), 1: (0, -1), -1: (-1, 1)}[chi(j)]


def p(j):
    return 13*j**3 + 14*j**2 + 12*j


def h(A, j):
    if any((m+j) % 19 == 0 for m in A):
        j = -j
    check(sum(p(m-j)-p(-m-j)-26*m**3 for m in A) % 19 == 0, "row phase")
    return tuple(sum(e(m-j)[i]-e(-m-j)[i] for m in A) for i in range(2))


def determinant(A):
    phase = (9*sum((m-n)**2 for m, n in combinations(A, 2))
             - 78*sum(m**3 for m in A) - sum(p(-m-n) for m in A for n in A))
    check(phase % 19 == 0, "determinant phase")
    return tuple(r-sum(e(-m-n)[i] for m in A for n in A)
                 for i, r in enumerate((-5, 0)))


def paired(A, j):
    # Sum over k consists of the cyclic shifts of this exponent vector.
    t = []
    for k in (1, 2, 3):
        v = [0, 0, 0]
        phase = -52*sum(m**3 for m in A)
        for m in A:
            for i in (m+j, m-j):
                phase += 7*i**3 + (18, 2, 13)[k-1]*i
                if i % 19:
                    n = next(n for n in range(9) if (chi(i)*4**n-i) % 19 == 0)
                    r = k*pow(2, -n, 7) % 7
                    v[min(r, 7-r)-1] += chi(i)
        check(phase % 19 == 0, "seventh phase")
        t.append(v)
    check(t[1] == t[0][-1:]+t[0][:2] and t[2] == t[0][1:]+t[0][:1], "cyclic labels")
    m = min(t[0])
    return (m, tuple(sorted(i-m for i in t[0])))


def row(A, j):
    terms = defaultdict(int)
    for i in range(19):
        a, b = h(A, i)
        c, d = h(A, 2*j-i)
        for q in (0, 1):
            terms[a+c+q, b+d] += 1
    a, b = determinant(A)
    c, d = h(tuple(-m for m in A), 2*j)
    terms[a+c, b+d] += 2
    terms[a+c+2, b+d] -= 2
    a, b = h(A, j)
    terms[2*a, 2*b] += 1
    terms[2*a+1, 2*b] -= 1
    return terms


ZERO, ONE, B = (0, 0, 0), (1, 0, 0), (0, 1, 0)
L = (-3, 1, 1)
TRACE = (-1, -2, 2)


def add(a, b):
    return tuple(x+y for x, y in zip(a, b))


def scale(n, a):
    return tuple(n*x for x in a)


def sub(a, b):
    return add(a, scale(-1, b))


def mul(a, b):
    c = [0]*5
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    for j in (4, 3):
        c[j-3] += c[j]
        c[j-2] += c[j]
    return tuple(c[:3])


def power(op, one, x, n):
    check(n >= 0, "negative power")
    a = one
    for _ in range(n):
        a = op(a, x)
    return a


LINV = power(mul, ONE, B, 9)


def lam(n):
    return power(mul, ONE, L if n >= 0 else LINV, abs(n))


def difference(A, j, k):
    left, right = row(A, j), row(A, k)
    c = defaultdict(lambda: ZERO)
    for a, b in left.keys() | right.keys():
        c[b] = add(c[b], scale(left[a, b]-right[a, b], lam(a)))
    return {i: x for i, x in c.items() if x != ZERO}


def certificate(A, j, k, shift, degree, residues):
    c = difference(A, j, k)
    check(min(c) == -shift and max(c)+shift == degree, "degree")
    a = [c.get(i-shift, ZERO) for i in range(degree+1)]
    check([(x+2*y+4*z) % 5 for x, y, z in a] == residues, "reduction")
    while len(a) > 2:
        t = a.pop()
        a[-1] = add(a[-1], mul(t, TRACE))
        a[-2] = sub(a[-2], mul(t, L))
    check(a == [ZERO, ZERO], "quadratic divisibility")
    return residues


def gcd5(a, b):
    a, b = a.copy(), b.copy()
    while b:
        while len(a) >= len(b):
            shift = len(a)-len(b)
            r = a[-1]*pow(b[-1], -1, 5)
            for i, c in enumerate(b):
                a[shift+i] = (a[shift+i]-r*c) % 5
            while a and not a[-1]:
                a.pop()
        a, b = b, a
    return [x*pow(a[-1], -1, 5) % 5 for x in a]


def qadd(x, y):
    return add(x[0], y[0]), add(x[1], y[1])


def qsub(x, y):
    return sub(x[0], y[0]), sub(x[1], y[1])


def qmul(x, y):
    a, b = x
    c, d = y
    bd = mul(b, d)
    return sub(mul(a, c), mul(L, bd)), add(add(mul(a, d), mul(b, c)), mul(TRACE, bd))


def qp(x, n):
    return power(qmul, (ONE, ZERO), x, n)


def evaluate(c):
    total = ZERO, ZERO
    for exponent, coeff in c.items():
        total = qadd(total, qmul((coeff, ZERO), qp(X if exponent >= 0 else XINV, abs(exponent))))
    return total


X = ZERO, ONE
XINV = mul(TRACE, LINV), scale(-1, LINV)


def main():
    a, b, c = (1, 1, -2), (1, 2, -3), (-1, -1, 2)
    for A, j, m, exps in [
        (a, 1, -1, (0, 0, 1)), (a, 5, -1, (0, 0, 1)), (a, 2, -2, (0, 0, 1)),
        (b, 0, 0, (0, 0, 2)), (b, 5, 0, (0, 0, 2)),
        (c, 1, 0, (0, 1, 1)), (c, 2, 1, (0, 1, 1)),
    ]:
        check(paired(A, j) == (m, exps), (A, j))
    f = certificate(a, 1, 5, 6, 15, [3,0,2,0,0,4,0,0,2,0,2,0,4,0,0,4])
    g = certificate(b, 0, 5, 8, 16, [3,0,4,0,2,0,2,2,0,0,3,2,2,3,2,0,3])
    check(gcd5(f, g) == [3, 2, 1], "residue gcd")
    check(mul(L, LINV) == ONE and qmul(X, XINV) == (ONE, ZERO), "inverses")
    Y = qmul(qp(X, 2), (LINV, ZERO))
    Yi = qmul(qp(XINV, 2), (L, ZERO))
    check(qadd(Y, Yi) == (scale(-1, mul(B, B)), ZERO), "quadratic trace")
    S_inv = qmul((sub(ONE, mul(B, B)), ZERO), Y)
    S = qsub((B, ZERO), S_inv)
    for A, y, total in [(a, Yi, S), (c, Y, S_inv)]:
        term = qmul((scale(2, sub(L, ONE)), ZERO), qsub(y, qp(y, 2)))
        check(evaluate(difference(A, 1, 2)) == qmul(term, total), ("power sum", A))
    print("PASS: seven cyclic rows, two divisibilities, gcd, trace and both power sums")


if __name__ == "__main__":
    main()
