"""Exact coefficient ranks for exponent_fields.tex. No transcendence assumptions in this check."""

from fractions import Fraction


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


# Z[x,y] in the basis 1,x,x^2,y,xy,x^2y.  The third root is -x-y.
def add(*args):
    return tuple(map(sum, zip(*args)))


def scale(n, v):
    return tuple(n*a for a in v)


def sub(a, b):
    return add(a, scale(-1, b))


def mul(a, b):
    # First reduce y^2 = -1-x^2-xy, then x^3 = 1-x.
    co = [[0]*7 for _ in range(3)]
    for i, ai in enumerate(a):
        for j, bj in enumerate(b):
            co[i//3+j//3][i%3+j%3] += ai*bj
    for i, c in enumerate(co[2][:5]):
        co[0][i] -= c
        co[0][i+2] -= c
        co[1][i+1] -= c
    for row in co[:2]:
        for i in range(6, 2, -1):
            row[i-3] += row[i]
            row[i-2] -= row[i]
    return tuple(co[0][:3]+co[1][:3])


def rank(columns):
    pivots = {}
    for c in columns:
        w = tuple(map(Fraction, c))
        for i in range(6):
            if w[i] and i in pivots:
                w = sub(w, scale(w[i], pivots[i]))
            if w[i]:
                pivots[i] = scale(1/w[i], w)
                break
    return len(pivots)


one = (1, 0, 0, 0, 0, 0)
x = (0, 1, 0, 0, 0, 0)
y = (0, 0, 0, 1, 0, 0)
z = scale(-1, add(x, y))


def coeffs(t):
    # Return 341*b and 341*g in each of the three cubic embeddings.
    t2 = mul(t, t)
    require(add(t, mul(t, t2)) == one, "cubic")
    num = add(scale(9, one), scale(3, t), scale(4, t2))
    t5 = mul(mul(t2, t2), t)
    require(mul(num, sub(one, t5)) == scale(11, one), "argument")
    den = add(scale(5, one), scale(4, t), scale(2, t2))
    b = add(scale(218, one), scale(-52, t), scale(48, t2))
    g = add(scale(-17, one), scale(-46, t), scale(-10, t2))
    require(mul(den, g) == scale(31, sub(scale(11, one), scale(2, num))),
            "reflection exponent")
    total = add(scale(-94308, one), scale(-75436, t), scale(-37720, t2))
    require(mul(den, add(b, scale(1714*341, one))) == scale(-31, total),
            "integer certificate exponent")
    return b, g


def main():
    d = mul(sub(x, y), mul(sub(y, z), sub(z, x)))
    require(mul(d, d) == scale(-31, one), "discriminant")
    b, g = coeffs(x)
    bc, gc = coeffs(y)
    br, gr = coeffs(z)
    require(b[1]*g[2]-b[2]*g[1] == 8*341, "cubic determinant")
    require(rank([one, add(g, gc, gr), add(b, bc, br)]) == 1, "traces")
    cubics = [one, x, mul(x, x), y, mul(y, y), z, mul(z, z)]
    require(rank(cubics) == 5 and rank(cubics+[d]) == 6, "additive span of three cubic fields")
    print("PASS three cubic fields span dimension five and omit the discriminant root.")
    # Ignore nonzero rational scalings.  Each list spans the exponents
    # after removing algebraic factors and clearing rational powers.
    u = sub(b, bc)
    v = sub(g, gc)
    size = [scale(-1, u), sub(scale(2, v), u)]
    with_phase = size+[add(g, gc)]
    values = [scale(-1, b), sub(scale(2, g), b), bc, sub(bc, scale(2, gc))]
    for name, generators, expected in [
        ("Q", [], (2, 3, 4)),
        ("quadratic", [d], (2, 3, 4)),
        ("K", [x, mul(x, x)], (2, 2, 2)),
        ("conjugate K", [y, mul(y, y)], (2, 2, 2)),
        ("real cubic", [z, mul(z, z)], (2, 2, 2)),
        ("N", [x, mul(x, x), y, mul(x, y), mul(mul(x, x), y)], (0, 0, 0))
    ]:
        basis = [one]+generators
        require(rank(basis) == len(basis), name)
        ranks = tuple(rank(basis+cols)-len(basis) for cols in (size, with_phase, values))
        require(ranks == expected, (name, ranks))
        print("PASS", name, ranks)


if __name__ == "__main__":
    main()
