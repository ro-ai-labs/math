"""Exact checks for the cubic reflection formulas. Uses only integer arithmetic."""

ZERO = (0, 0, 0)
ONE = (1, 0, 0)
X = (0, 1, 0)
SQUARE = (0, 0, 1)


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


def add(*values):
    return tuple(map(sum, zip(*values)))


def scale(n, u):
    return tuple(n*x for x in u)


def mul(a, b):
    p = [0]*5
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            p[i+j] += x*y
    for i in [4, 3]:
        p[i-3] += p[i]
        p[i-2] -= p[i]
    return tuple(p[:3])


def power(x, n):
    acc = ONE
    for _ in range(n):
        acc = mul(acc, x)
    return acc


def mod(a, q):
    return tuple(x % q for x in a)


def half(a):
    require(mod(a, 2) == ZERO, "exact division by two")
    return tuple(x//2 for x in a)


def main():
    beta = add(ONE, SQUARE)
    require(mul(beta, X) == ONE and add(X, power(X, 3)) == ONE, "cubic")
    A = add(beta, power(beta, 3), scale(-1, ONE))
    B = add(ONE, scale(3, SQUARE))
    require(A == (2, 1, 2) and mul(A, B) == (5, 4, 2), "reflection coefficient")
    numerator = (3, -1, 3)
    second = add(ONE, scale(-1, power(beta, 2)), scale(-1, power(beta, 6)))
    require(add(mul(second, numerator), mul(B, add(scale(2, power(beta, 5)), A))) == ZERO,
            "second moment")
    for v in [X, SQUARE]:
        W = add(ONE, scale(2, v))
        D = mul(B, W)
        DX = mul(numerator, W)
        D2 = mul(D, D)
        AD = mul(A, D)
        require(mod(DX, 2) == mod(D2, 2) and mod(AD, 2) == ONE, "parity")
        for a in [D, D2, add(scale(2, ONE), scale(-1, D2)), AD]:
            require(mod(a, 3) != ZERO, "exact additive order at three")
        for k in range(1, 33):
            q = 3**k
            a = half(add(scale(q, DX), scale(-1, D2)))
            t = half(add(scale(q, ONE), scale(-1, AD)))
            values = [(1, add(scale(q, ONE), scale(-1, t))), (-1, t)]
            for sign, x in [(1, add(a, ONE)), (1, D), (-1, a), (-1, ONE)]:
                values.extend([(sign, x), (-sign, mul(beta, x)),
                               (-sign, mul(power(beta, 3), add(x, scale(-q, X))))])
            for _, x in values:
                require(mod(x, 3) != ZERO, ("additive order", k))
            for j in range(3):
                require(add(*(scale(s, power(x, j)) for s, x in values)) == ZERO,
                        ("balance", k, j))
            require(add(scale(q, ONE), scale(-2, t)) == mul(mul(A, B), W),
                    ("exponent", k))
    print("PASS cubic constants, parity and all-level moment identities.")
    print("PASS both fourteen-factor products through 3^32.")


if __name__ == "__main__":
    main()
