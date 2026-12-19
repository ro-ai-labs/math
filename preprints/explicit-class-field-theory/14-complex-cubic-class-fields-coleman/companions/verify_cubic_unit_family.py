#!/usr/bin/env python3
"""Check the exact recurrences and local norm tests in cubic_unit_family.tex.

Run with python3 -IBO verify_cubic_unit_family.py. No external dependencies.
"""


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def mul(a, b):
    """Power-basis multiplication in Z[theta] using theta^3 = 1 - theta."""
    c = [0]*5
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    for k in (4, 3):
        c[k-3] += c[k]
        c[k-2] -= c[k]
    return tuple(c[:3])


def norm_certificate(p, ell, expected):
    """Trace(x), trace(1/x), norm(Phi_p(x)) for x = theta^(p^(n-1))."""
    a, b = 0, 1
    seen, rows = {}, []
    while (a, b) not in seen:
        seen[a, b] = len(rows)
        if p == 2:
            q = a+b+2
            next_pair = (a*a-2*b, b*b-2*a)
        else:
            q = a*a+a*b+b*b
            next_pair = (a**3-3*a*b+3, b**3-3*a*b+3)
        rows.append((a, b, q % ell))
        a, b = (entry % ell for entry in next_pair)
    pre = seen[a, b]
    require(rows == expected and pre == (3 if p == 2 else 1), ("norm orbit", p))
    require(all(pow(q, (ell-1)//p, ell) not in (0, 1) for _, _, q in rows[pre:]),
            ("power residue among periodic norms", p))
    print(f"Norm test p={p} ell={ell} pre={pre} period={len(rows)-pre} rows={rows}")


def algebra_checks():
    one, t, t2 = (1, 0, 0), (0, 1, 0), (0, 0, 1)
    phi4, phi3 = (1, 0, 1), (1, 1, 1)
    require(mul(t, phi4) == one and mul(t2, phi3) == one, "exceptional norms")
    q = (1, 1, 0)
    q8 = q
    for _ in range(3):
        q8 = mul(q8, q8)
    require(tuple((x-y) % 4 for x, y in zip(q, q8)) == (2, 0, 2),
            "quadratic translate")
    require(mul(q, (1, 1, -1)) == (0, 3, 0), "quadratic relation")
    print("At two: q=theta+1, q-q^8=2*(1+theta^2) mod 4")
    print("B_(2,1)*B_(2,3)=3*theta")
    q16 = power(t, 8, 17**2)
    require(q16 == (17**2 - 2, 3, 0) and norm((-1, 3, 0)) == 17, "dyadic norm")
    require((6**3 + 6 - 1) % 17 == 0 and pow(6, 8, 17) == 16, "root at 17")
    require(pow(6**2 - 12, 8, 17) == 16, "irreducible quadratic at 17")


def power(x, exponent, mod):
    out = (1, 0, 0)
    while exponent:
        if exponent & 1:
            out = tuple(t % mod for t in mul(out, x))
        x = tuple(t % mod for t in mul(x, x))
        exponent //= 2
    return out


def norm(x):
    """Determinant of multiplication on the integral power basis."""
    (a, b, c), (d, e, f), (g, h, i) = [mul(x, row) for row in
                                        ((1, 0, 0), (0, 1, 0), (0, 0, 1))]
    return a * (e*i-f*h) - b * (d*i-f*g) + c * (d*h-e*g)


def norm_coefficient(p, n, k):
    mod = p**(n+1)
    x = power((0, 1, 0), k*p**(n-1), mod)
    value = (1, 0, 0)
    for _ in range(p-1):
        a, b, c = mul(value, x)
        value = ((a+1) % mod, b % mod, c % mod)
    delta = (norm(value)-1) % mod
    require(delta % p**n == 0, ("norm congruence", p, n, k))
    return delta // p**n


def local_tests():
    for n in range(1, 9):
        require(norm_coefficient(3, n, 5 if n % 2 else 1) == 1, ("three", n))
        require(norm_coefficient(31, n, 1) == (9 if n == 1 else 24), ("31", n))
    # With p=37 the first power alone fails at every odd level.
    for p in (5, 7, 11, 13, 17, 19, 23, 29, 37, 41, 43, 47):
        linear = sum((x**3+x-1) % p == 0 for x in range(p))
        h = {0: 3, 1: 2, 3: 1}[linear]
        good = power((0, 1, 0), p**h-1, p*p) != (1, 0, 0)
        pairs = [(norm_coefficient(p, n, 1), norm_coefficient(p, n, 2))
                 for n in range(1, 2*h+1)]
        require(pairs[:h] == pairs[h:], ("period", p))
        require(all(any(pair) == good for pair in pairs), ("two choices", p))
        if p == 37:
            require(pairs[:h] == [(0, 14), (28, 25)], "37 first power")
        print(f"p={p} period bound={h} local test={good} coefficient pairs={pairs[:h]}")


if __name__ == "__main__":
    algebra_checks()
    local_tests()
    norm_certificate(2, 3, [(0, 1, 0), (1, 1, 1), (2, 2, 0), (0, 0, 2)])
    norm_certificate(3, 31, [(0, 1, 1), (3, 4, 6), (25, 0, 5), (4, 3, 6), (0, 25, 5)])
    require(all(pow(t, 30, 31) == 1 and pow(t, 6, 31) != 1 and pow(t, 10, 31) != 1
                for t in (28, 17)), "orders at ramified prime")
    require(all((t**3+t-1) % 31 == 0 for t in (28, 17)), "roots at ramified prime")
    print("PASS: unit identities, norm recurrences and local tests")
