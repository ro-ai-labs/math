"""Period constants and Manin relations for the weight-three CM form of level 11.

Run python3 -IBO verify_lambert_symbols.py. No floating point arithmetic.
"""
from fractions import Fraction


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


def cm_constants():
    """Check the isogeny coefficients after dividing out powers of T."""
    def mul(x, y):
        # Coordinates in Z[rho], where rho^2 = rho - 3.
        a, b = x
        c, d = y
        return (a*c-3*b*d, a*d+b*c+b*d)

    r2 = mul((0, 1), (0, 1))
    r4 = mul(r2, r2)
    r6 = mul(r4, r2)
    h2 = (r2[0]-3, r2[1])  # 2h/T
    square = mul(h2, h2)
    cube = mul(h2, square)
    g2, g3 = 66, Fraction(847, 8)
    for i in range(2):
        require((r4[i]+9*(i == 0))*g2 == 30*square[i], "quadratic term")
        require((r6[i]+27*(i == 0))*8*g3 == 280*cube[i]-168*g2*h2[i],
                "quartic term")
    require(g2**3-27*g3**2 == -Fraction(99, 4)**3, "discriminant")
    scale = Fraction(-3, 2)
    require(g2/scale**2 == Fraction(88, 3) and
            g3/scale**3 == -Fraction(847, 27), "scaled invariants")
    require(-11*scale*2 == 33, "real period squared over L(f,2)")


def symbol(c, d):
    """Two rows encoding the symbol at a nonzero bottom row modulo 11."""
    c, d = c % 11, d % 11
    require(c or d, "zero bottom row")
    j = d*pow(c, -1, 11) % 11 if c else 11
    sign = 1 if pow(c or d, 5, 11) == 1 else -1
    return [[sign*int(k == 2*j+i) for k in range(24)] for i in range(2)]


def combine(matrix, pair):
    return [[a*x+b*y for x, y in zip(*pair)] for a,b in matrix]


def minus(left, right):
    return [[x-y for x, y in zip(r,s)] for r, s in zip(left, right)]


def manin(c, d, order):
    """v(c,d) plus S v((c,d)S), or v + D v + D^2 v."""
    M = ((0, -1), (1, 0 if order == 2 else -1))
    u = symbol(c, d)
    for power in range(1, order):
        c, d = d, -c+M[1][1]*d
        v = symbol(c, d)
        for _ in range(power):
            v = combine(M, v)
        u = [[x+y for x, y in zip(r,s)] for r, s in zip(u, v)]
    return u


def solve(matrix, rhs):
    a = [list(map(Fraction, r+s)) for r, s in zip(matrix, rhs)]
    det = Fraction(1)
    for i in range(24):
        j = next(j for j in range(i, 24) if a[j][i])
        if i != j:
            a[i], a[j] = a[j], a[i]
            det = -det
        pivot = a[i][i]
        det *= pivot
        a[i] = [x/pivot for x in a[i]]
        for j in range(24):
            if j != i and a[j][i]:
                a[j] = [x-a[j][i]*y for x, y in zip(a[j], a[i])]
    require(det == -2, "determinant")
    return [r[24:] for r in a]


def main():
    cm_constants()
    labels = [(1, j) for j in range(11)] + [(0, 1)]
    eqs = []
    for j in (0, 1, 2, 3, 4, 6):
        eqs += manin(1, j, 2)
        if j < 4:
            eqs += manin(1, j, 3)
    J = symbol(0, 1)
    hecke = minus(combine(((2, 0), (2, 1)), symbol(2, 1)),
                  combine(((3, -1), (0, 0)), J))
    eqs += hecke+J
    rhs = [[0, 0]]*22+[[1, 0], [0, 1]]
    values = solve(eqs, rhs)
    for c, d in labels:
        for order in (2, 3):
            for r in manin(c, d, order):
                for i in range(2):
                    require(sum(x*t[i] for x, t in zip(r, values)) == 0,
                            "Manin relation")
    for a, b in values:
        require((a+b).denominator == (2*b).denominator == 1,
                "value outside the quadratic order")
    require(values[22] == [1, 0], "generator 1")
    C = [sum(x*t[i] for x, t in zip(symbol(2, 1)[0], values)) for i in range(2)]
    require(C == [Fraction(3, 2), Fraction(-1, 2)], "generator 1+rho")
    print("PASS. CM invariants, determinant -2, 24 entries in the order, generators 1 and 1+rho.")


if __name__ == "__main__":
    main()
