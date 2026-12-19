"""Exact integral smoothing lifts in the D=-31 tower. Run with python3 -IBO.

No number-field code or floating point. Inputs from Paper 14, Eq. (bezout27).
"""

from math import gcd


def require(condition, reason):
    if not condition:
        raise ArithmeticError(reason)


A = [6, 3, 8, -6, 4, 4, -6, 8, -7, 3, 6, -7, 8, 5, -3, 3, 5, 0,
     7, -7, 1, -3, 0, -7, -7, -1, -8]
B = [-4, -3, -6, 4, -3, -3, 4, -6, 5, -2, -5, 5, -6, -4, 2,
     -2, -4, 0, -5, 5, 0, 2, 0, 5, 6, 1, 6]


def project(v, m):
    require(len(v) % m == 0, "bad projection")
    return [sum(v[i::m]) for i in range(m)]


def value(v):
    acc = 0
    for x in reversed(v):
        acc = -13 * acc + x
    return acc


def height(v):
    return max(map(abs, v))


def apply_g(b, q, k):
    return [b[i-k] - q*x for i, x in enumerate(b)]


def check(a, terms):
    y = [-13*x - a[i-1] for i, x in enumerate(a)]
    for q, k, b in terms:
        require(len(b) == len(a) and 0 <= k < len(a), "wrong ring")
        for i, x in enumerate(apply_g(b, q, k)):
            y[i] += x
    return y == [2] + [0]*(len(a)-1)


def solve(y, denominator=1):
    """Numerators of (13+X)^(-1) y, with prescribed common denominator."""
    d = 13**len(y) + 1
    prev, rem = divmod(value(y)*denominator, d)
    require(not rem, "inexact cyclic division")
    out = []
    for x in y:
        prev, rem = divmod(denominator*x - prev, 13)
        require(not rem, "inexact recurrence")
        out.append(prev)
    return out


def balance(b, old):
    """Round the real correction fibrewise with exact integer arithmetic."""
    m = len(old)
    require(len(b) == 3*m, "wrong lift size")
    d = 13**(3*m)+1
    w = solve([old[i % m] - 3*x for i, x in enumerate(b)], d)
    den = 3*d
    rounded = [x//den for x in w]
    for i in range(m):
        fibre = [i, i+m, i+2*m]
        count, rem = divmod(sum(w[j] % den for j in fibre), den)
        require(not rem and count <= 2, "nonintegral fibre sum")
        for j in sorted(fibre, key=lambda j: w[j] % den, reverse=True)[:count]:
            rounded[j] += 1
    require(all(abs(den*z-x) <= 2*d for z, x in zip(rounded, w)), "rounding")
    out = [x + 13*rounded[i] + rounded[i-1] for i, x in enumerate(b)]
    require(project(out, m) == old and 3*height(out) <= height(old)+28, "height")
    return out


def digits(x, m):
    out = []
    for _ in range(m):
        digit = (x+6) % 13 - 6
        out.append(digit)
        x = (digit-x)//13
    out[-1] -= 13*x
    return out


def lift(a, b, k, q=17):
    """Correct in the kernel of projection using g=X^k-17 or 1-q."""
    m, M = len(a), 3*len(a)
    A0, B0 = a+[0]*(2*m), b+[0]*(2*m)
    y = apply_g(B0, 17, k)
    y[0] -= 2
    error = [x-13*A0[i]-A0[i-1] for i, x in enumerate(y)]
    require(not any(project(error, m)), "old identity")
    C = (13**M+1)//(13**m+1)
    target, rem = divmod(value(error), (-13)**m-1)
    shift = k if q == 17 else 0
    minus_g = q-(-13)**shift
    require(not rem and gcd(C, minus_g) == 1, "obstruction")
    poly = digits(target*pow(minus_g, -1, C) % C, 2*m) + [0]*m
    correction = [poly[i-m]-x for i, x in enumerate(poly)]
    if q == 17:
        new_b = balance([x+z for x, z in zip(B0, correction)], b)
        terms = [(17, k, new_b)]
        y = apply_g(new_b, 17, k)
        y[0] -= 2
    else:
        new_b = B0
        c = balance(correction, [0]*m)
        require(not any(project(c, m)) and any(c), "new prime")
        y = [x+(1-q)*z for x, z in zip(y, c)]
        terms = [(17, k, new_b), (q, 0, c)]
    new_a = solve(y)
    require(project(new_a, m) == a and project(new_b, m) == b, "projection")
    require(check(new_a, terms), "lifted identity")
    require(12*height(new_a) <= 2+sum((r+1)*height(v) for r, _, v in terms),
            "height of first coordinate")
    print("m =", M, "shift =", k, "primes 13 and", [r for r, _, _ in terms],
          "heights", [height(new_a)]+[height(v) for _, _, v in terms])
    return new_a, new_b


def fixed_support():
    """Verify the seed and every local case in the four-ideal lift."""
    from itertools import product

    states = ((0, 0), (1, 0), (-1, 0), (1, -1), (2, -1), (-1, 1), (-2, 1))
    digits = (
        "023204215421045142220001505023144121426322242050202560204032205036340221322506005"
        "132200236036426030451005005014532636005300030002005515334501545000132400110510520"
        "344122130040340000450006502400601540040011121351125205402613532245321310361200516"
    )
    require(len(digits) == 243, "seed size")
    a, b = map(list, zip(*(states[int(t)] for t in digits)))
    require((a[0], b[0]) in ((0, 0), (-1, 0)), "origin")
    double = [2*(i == 0) + 13*a[i] + a[i-1] + 17*b[i] - b[i-156] for i in range(243)]
    require(all(v % 2 == 0 for v in double), "seed parity")
    c = [v//2 for v in double]
    for m, k, heights in [(243, 156, (2, 1, 8)), (81, 75, (3, 2, 7)), (27, 21, (8, 6, 0))]:
        require(pow(13, k, 3*m) == -17 % (3*m), "seed shift")
        u, v, w = [project(x, m) for x in (a, b, c)]
        require(tuple(map(height, (u, v, w))) == heights, "seed heights")
        require(check(u, [(17, k, v), (-1, 0, w)]), "four-ideal identity")
    require((u, v, w) == (A, B, [0]*27), "prescribed column")

    for u, v in states:
        require(abs(13*u+17*v) <= 13, "coefficient bound")
        for bits in product(range(2), repeat=3):
            if (sum(bits)-u) % 2:
                continue
            for pos in range(3):
                fibre = [v if j == pos else 0 for j in range(3)]
                choices = [[e for e, f in states if f == t and e % 2 == h]
                           for h, t in zip(bits, fibre)]
                values = [t for t in product(*choices) if sum(t) == u]
                require(values, "no local lift")
                if v == 0 and u in (0, -1):
                    require(any(t[0] in (0, -1) for t in values), "origin lift")

    for q, triples in [(47, ((2, 2, -1), (3, 0, -1))),
                       (67, ((1, 3, -2), (3, 0, -2)))]:
        for i, (x, y, z) in enumerate(triples):
            norm = (x**3 - 2*x*x*z + x*(y*y - 3*y*z + z*z)
                    + y**3 + y*z*z + z**3)
            require(norm == q and pow(x+9*y+81*z, 5, 11) == [1, 10][i],
                    "norm and sign")
    print("Fixed support: seed heights (2,1,8), all fibre cases verified.")


def main():
    fixed_support()
    a, b = A, B
    k = 0
    for n in range(1, 12):
        m = 3**n
        # 13 has order m modulo 3m. Recover 17 up to sign.
        choices = [i for i in range(k, m, m//3) if pow(13, i, 3*m) == -17 % (3*m)]
        require(len(choices) == 1, "Artin shift")
        k, = choices
        require(gcd(13**m+1, (-13)**k-17) == 2, "fixed pair")
        if n <= 3:
            require(check(project(A, m), [(17, k, project(B, m))]), "input")
        if n == 4:
            require(not check(A+[0]*54, [(17, k, B+[0]*54)]), "naive lift")
            q = 30133
            require(q % 243 == 1 and all(q % i for i in range(2, 174)), "prime")
            lift(A, B, k, q)
        if 4 <= n <= 8:
            a, b = lift(a, b, k)
            require(height(a) <= 19 and height(b) <= 13, "two-prime height")
    require(check(project(A, 1), [(17, 0, project(B, 1))]), "base")
    # Negative control. At m=1, 1-315= -314 gives gcd(14,314)=2.
    # At m=3 the same row has a new obstruction 157.
    require(gcd(14, 314) == 2 and gcd(13**3+1, 314) == 314, "negative control")
    print("PASS. Fixed pair gcd through 3^11, compatible columns through 3^8.")


if __name__ == "__main__":
    main()
