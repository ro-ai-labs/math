"""Certified singular-modulus traces for the split ray tower (python-flint 0.9)."""

from math import gcd, isqrt

from flint import acb, acb_poly, arb, ctx, fmpz_poly


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def forms(D):
    """Primitive reduced positive forms with discriminant -D, once each."""
    for a in range(1, isqrt(D // 3) + 1):
        for b in range(1 - a, a + 1):
            c, rem = divmod(b*b + D, 4*a)
            if rem or a > c or (a == c and b < 0):
                continue
            if gcd(a, b, c) == 1:
                yield a, b, c


def pair_at_11(tau, a, b):
    # The unique O-stable index-11 sublattice in <1,tau>.
    if a % 11 == 0:
        require(b % 11 == 0, "vertical line")
        return 11*tau
    root = -b * pow(2*a, -1, 11) % 11
    return (tau - root)/11


def trace_polynomial(d):
    m = 3*d
    D = 11*m*m
    # More than the sum of the bit sizes of the large principal parts.
    ctx.prec = 512*d + 512
    imaginary = acb(0, arb(D).sqrt())
    jvals, neighbors = [], []
    for a, b, _ in forms(D):
        tau = (imaginary - b)/(2*a)
        jvals.append(tau.modular_j())
        neighbors.append(pair_at_11(tau, a, b).modular_j())
    require(len(jvals) == 2*d, "ring class number")
    pairs = []
    for value in neighbors:
        hits = [i for i, z in enumerate(jvals) if value.overlaps(z)]
        require(len(hits) == 1, "neighbor ambiguous")
        pairs.append(hits[0])
    require(all(i != k and pairs[k] == i for i, k in enumerate(pairs)),
            "involution without fixed points")
    roots = [jvals[i] + jvals[k] for i, k in enumerate(pairs) if i < k]
    require(len(roots) == d and all(not z.overlaps(v) for i, z in enumerate(roots)
                                    for v in roots[:i]), "distinct traces")
    w = (1 + imaginary/m)/2
    alpha = (m*w).modular_j() + (m*(w-6)/11).modular_j()
    require(alpha.overlaps(roots[0]) and all(abs(alpha) > abs(v) for v in roots[1:]),
            "dominant trace")
    poly = acb_poly([1])
    for z in roots:
        poly *= acb_poly([-z, 1])
    coeff = []
    for z in poly.coeffs():
        k = z.real.unique_fmpz()
        require(k is not None and 0 in z.imag, "integer recovery")
        coeff.append(k)
    P = fmpz_poly(coeff)
    require(P.degree() == d and P[d] == 1, "monicity")
    return P


def main():
    x = fmpz_poly([0, 1])
    for d in (1, 3, 9, 27):
        P = trace_polynomial(d)
        print(f"d = {d}, {2*d} forms, degree {P.degree()}, "
              f"max coefficient bits {max(int(a).bit_length() for a in P.coeffs())}")
        if d == 1:
            print(P)
        if d == 3:
            y = fmpz_poly([-52743815358832079543584598664017035788288,
                           -1451755734801743141341714935242860724224,
                           -8750493495941170701755642224460343607296])
            f = x**3 + 6*x - 1
            require(P(y) % f == 0 and all(f(t) for t in (1, -1)), "cubic model")
    print("PASS. Trace polynomials and the small cubic model agree.")


if __name__ == "__main__":
    main()
