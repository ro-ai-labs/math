"""Finite checks for bernoulli_defect.tex. Run python3 -IBO verify_bernoulli_defect.py.

Python 3.9+ standard library only. Exact arithmetic in Q[t]/(t^3+t-1).
This checks the two edge geometries, the residue table, and all bin
corrections at conductors 9, 27 and 81. It does not evaluate infinite
products, prove the modular law or test the conjectural algebraic units.
"""

from fractions import Fraction
from itertools import product
from math import gcd


ONE = (1, 0, 0)
T = (0, 1, 0)
T2 = (0, 0, 1)
DELTA = (5, -2, 1)
SQUARES = (1, 3, 4, 5, 9)
U, V = (0, 0, -1), (-1, 0, 0)
# A, B, positive generator of the smoothing ideal, character
EDGES = {
    13: ((-3, -1, 0), (-3, -3, -1), (3, 1, 3), -1),
    17: ((-2, 1, 0), (-2, -2, 1), (2, -1, 2), 1),
}
TOTAL = (0, Fraction(-217, 2178), Fraction(59, 2178))
ZERO = (0, 0, 0)


def require(condition, reason):
    if not condition:
        raise ArithmeticError(reason)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def cross(a, b):
    return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])


def add(*terms):
    return tuple(map(sum, zip(*terms)))


def scale(k, a):
    return tuple(k*x for x in a)


def sub(a, b):
    return add(a, scale(-1, b))


def mul(x, y):
    a, b, c = x
    d, e, f = y
    u, v = b*f+c*e, c*f
    return (a*d+u, a*e+b*d-u+v, a*f+b*e+c*d-v)


def norm(x):
    a, b, c = x
    return a**3 - 2*a*a*c + a*c*c + a*b*b - 3*a*b*c + b**3 + b*c*c + c**3


def inv(x):
    cols = (x, mul(T, x), mul(T2, x))
    cofactor = cross(*tuple(zip(*cols))[1:])
    y = scale(Fraction(1, norm(x)), cofactor)
    require(mul(x, y) == ONE, "cubic inverse")
    return y


def pull(row, a):
    return tuple(dot(row, mul(a, x)) for x in (ONE, T, T2))


def dual(rows):
    a, b, c = rows
    det = dot(a, cross(b, c))
    require(abs(det) == 1, "unimodular triangle")
    return det, [scale(det, w) for w in (cross(b, c), cross(c, a), cross(a, b))]


def geometry():
    require(mul(DELTA, (2, 1, 0)) == (11, 0, 0) and norm(DELTA) == 121,
            "shift numerator")
    require(inv(T) == (1, 0, 1) and pull(U, inv(T)) == V, "common edge")
    require(tuple(x % 11 for x in sub(mul(T, DELTA), scale(9, DELTA))) == ZERO,
            "unit action on the square condition")
    for p, (a, b, beta, chi) in EDGES.items():
        require(norm(beta) == p and dot(beta, (1, 6, 36)) % p == 0, "ideal")
        require(dot(beta, (1, -2, 4))**5 % 11 == chi % 11, "character")
        require(pull(U, beta) == a and pull(V, beta) == b and pull(a, inv(T)) == b,
                "transport of rows")
        gamma = cross(a, b)
        require(mul(beta, gamma) == scale(p, T), "enlarged period")
        coeffs = {}
        for rows, sign in (((a, U, V), 1), ((a, b, V), -1)):
            det, cols = dual(rows)
            require(all(dot(row, DELTA) % 11 for row in rows), "off the walls")
            den = mul(cols[0], mul(cols[1], cols[2]))
            require(norm(den) % 3, "unit at three")
            for row, col in zip(rows, cols):
                term = scale(sign*det, mul(col, inv(den)))
                coeffs[row] = add(coeffs.get(row, ZERO), term)
        require(add(coeffs[a], mul(T2, coeffs[b])) ==
                scale(Fraction(1, p), mul(inv(T), mul(beta, beta))), "first row pair")
        require(add(coeffs[U], mul(T2, coeffs[V])) == scale(-1, inv(T)),
                "second row pair")
    print("Both transports and all four unimodular triangles pass.")


def residue_table():
    require(sum(2*((-4*h) % 11)-11 for h in SQUARES) == 11, "digit sum")
    for z, t in product(range(3), (1, 2)):
        total = 0
        for x, y in product(range(3), repeat=2):
            a = (x, y, z)
            if norm(a) % 3 != t:
                continue
            weight = y*y + 2*x*z - z*z
            require(mul(inv(T), mul(a, a))[1] == weight, "theta coefficient")
            dx = 3*x*x - 4*x*z + z*z + y*y - 3*y*z
            dy = 2*x*y - 3*x*z + 3*y*y + z*z
            require((dx % 3 == dy % 3 == 0) == (x == t and y == z == 0),
                    "singular fibre")
            require(dx % 3 or dy % 3 or weight % 3 == 0, "singular weight")
            total += weight
        require(total % 3 == (2 if z == 0 else 0), "weighted fibre")
    # Each lift contributes a digit 2q-11. The sum over all three
    # lifts equals the original digit minus 2, before twisting by h.
    for q in range(11):
        lifted = [((q-u)*pow(3, -1, 11)) % 11 for u in range(3)]
        require(sum(2*w-11 for w in lifted) == 2*q-13, "digit recurrence")
    print("Weighted norm fibres, digit sum and digit recurrence pass.")


def moments(w, a, b, c):
    # First and third moments in the order used in triangle().
    w[0] += a
    w[1] += b
    w[2] += c
    aa, bb, cc = a*a, b*b, c*c
    w[3] += aa*a
    w[4] += aa*b
    w[5] += aa*c
    w[6] += a*bb
    w[7] += a*b*c
    w[8] += a*cc
    w[9] += bb*b
    w[10] += bb*c
    w[11] += b*cc
    w[12] += cc*c


def triangle(rows, w, q):
    det, (a, b, c) = dual(rows)
    linear = add(scale(w[0], a), scale(w[1], b), scale(w[2], c))
    s2 = add(mul(a, a), mul(b, b), mul(c, c))
    triples = ((a,a,a), (a,a,b), (a,a,c), (a,b,b), (a,b,c),
               (a,c,c), (b,b,b), (b,b,c), (b,c,c), (c,c,c))
    weights = (1, 3, 3, 3, 6, 3, 1, 3, 3, 1)
    cubic = add(*(scale(n*m, mul(x, mul(y, z)))
                  for (x, y, z), m, n in zip(triples, weights, w[3:])))
    numerator = sub(cubic, scale(q*q, mul(s2, linear)))
    return scale(Fraction(-det, 48*q**3), mul(numerator, inv(mul(a, mul(b, c)))))


def bin_sums(r):
    s, q = r//3, 11*r
    labels = {sign*pow(2, j, r) % r: j for j in range(s) for sign in (-1, 1)}
    require(len(labels) == 2*s, "labels up to sign")
    tables = [[[0]*13 for _ in range(s)] for _ in range(4)]
    counts = [0]*s
    inverse = pow(121, -1, r)
    for h in SQUARES:
        for i, j, k in product(range(r), repeat=3):
            x, y, z = 5*h+11*i, -2*h+11*j, h+11*k
            key = norm((x, y, z))*inverse % r
            if key % 3 == 0:
                continue
            idx = labels[key]
            counts[idx] += 1
            u, v = 2*(-z % q)-q, 2*(-x % q)-q
            a13, b13 = 2*((-3*x-y) % q)-q, 2*((-3*x-3*y-z) % q)-q
            a17, b17 = 2*((-2*x+y) % q)-q, 2*((-2*x-2*y+z) % q)-q
            moments(tables[0][idx], a13, u, v)
            moments(tables[1][idx], a13, b13, v)
            moments(tables[2][idx], a17, u, v)
            moments(tables[3][idx], a17, b17, v)
    require(counts == [80*s*s]*s, "shift counts")
    result = {}
    for offset, (p, (a, b, _, _)) in enumerate(EDGES.items()):
        result[p] = [sub(triangle((a, U, V), t1, q), triangle((a, b, V), t2, q))
                     for t1, t2 in zip(tables[2*offset], tables[2*offset+1])]
    return result, labels


def check_layer(r, previous):
    s = r//3
    sums, labels = bin_sums(r)
    if r == 9:
        expected = {
            13: [((217,109,-247),3861), ((-269686,53189,-9539),169884),
                 ((192638,-48871,17929),169884)],
            17: [((-9079,248,-344),5049), ((175507,16156,-2644),55539),
                 ((-6508,-1480,520),5049)],
        }
        for p, rows in expected.items():
            require(sums[p] == [scale(Fraction(1, d), v) for v, d in rows],
                    f"triangle table at {p}")
        difference = list(map(sub, sums[13], sums[17]))
        for rows, determinant in zip((sums[13], sums[17], difference),
                                     (Fraction(91651, 4969107), Fraction(13504, 772497),
                                      Fraction(41237, 478690641))):
            require(rows[0][1]*rows[1][2] - rows[0][2]*rows[1][1] == determinant,
                    "rank-two determinant")
    common = {}
    for p, k in sums.items():
        chi = EDGES[p][-1]
        shift = labels[p % r]
        order = s//gcd(s, shift)
        d = p*chi
        c = [scale(Fraction(-2, d**order-1),
                   add(*(scale(d**(order-1-i), k[(j+(i+1)*shift) % s])
                         for i in range(order)))) for j in range(s)]
        common[p] = [sub(x, scale(2, y)) for x, y in zip(c, k)]
        for j in range(s):
            h = (j+shift) % s
            require(sub(c[h], scale(d, c[j])) == scale(2, k[h]), "difference equation")
            for x, residue in ((k[j], {13: 8, 17: 2}[p]),
                               (common[p][j], 7)):
                y = 3*r*x[1]
                require(y.denominator % 3 and
                        (y.numerator-residue*y.denominator) % 9 == 0,
                        "second theta digit")
            for x in (k[j], c[j]):
                y = 3*r*x[1]
                require(y.denominator % 3 and (y.numerator-2*y.denominator) % 3 == 0,
                        "theta residue")
        require(add(*c)[1:] == scale(Fraction(chi, p), TOTAL)[1:], "total correction")
        if previous is not None:
            for j, lower in enumerate(previous[p]):
                gap = sub(add(*k[j::(s//3)]), lower)
                require(gap[1:] == (0, 0) and gap[0].denominator == 1,
                        "projection modulo integers")
    for i in range(s):
        require(common[13][i][1:] == common[17][i][1:], "common correction")
        require(sums[13][i][1:] != sums[17][i][1:], "two-edge separation")
    print(f"R = {r}, {s} bins of {80*s*s} shifts, two digits and separation pass.")
    return sums


def main():
    geometry()
    residue_table()
    previous = None
    for r in (9, 27, 81):
        previous = check_layer(r, previous)


if __name__ == "__main__":
    main()
