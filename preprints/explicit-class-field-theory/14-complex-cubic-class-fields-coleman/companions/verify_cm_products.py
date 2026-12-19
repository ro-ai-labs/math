#!/usr/bin/env python3
"""Finite certificates for products of elementary singular moduli.

Tested with python-flint 0.9.0. Run python3 -BO verify_cm_products.py.

Enumerate the 88 discriminants -d with 1 < h and elementary class group
in 3 <= d <= 7392. No assertion about discriminants beyond this interval
is needed here. Each discriminant occurs at most once in a product.

For an automorphism fixing the product, fixed[d] records squareclasses
it must fix IF d occurs. For a moving squareclass a, take the norm to
Q(sqrt(a)). Terms outside the a-column have rational norm there. Within
the column the relative norm M of each root is one of two conjugates,
raised to [compositum : Q(root)]. Thus the ratios M/M' must satisfy a
multiplicative relation with nonzero integer exponents on the selected rows.
This supplies both the odd-valuation test and the final rank tests.
"""

from collections import defaultdict
from itertools import product
from math import gcd, isqrt, prod

from flint import acb, acb_poly, arb, ctx, fmpz, fmpz_mat, fmpz_poly

from verify_cm_elementary import census
from verify_cm_sums import require as check


def elementary_forms(d):
    # Reduced primitive forms with nonnegative middle coefficient.
    # An interior form with b>0 has a distinct reduced inverse.
    forms = []
    for a in range(1, isqrt(d//3)+1):
        for b in range(d % 2, a+1, 2):
            c, rem = divmod(b*b+d, 4*a)
            if rem or c < a or gcd(a, b, c) != 1:
                continue
            if b and b != a and a != c:
                return []
            forms.append((a, b, c))
    return forms


def disc(a):
    return a if a % 4 == 1 else 4*a


def labels(d):
    for a in range(2, d+1):
        v, rem = divmod(d, disc(a))
        if not rem and v % 4 in (0, 3) and all(a % (j*j) for j in range(2, isqrt(a)+1)):
            yield a


def represented(d, form):
    a, b, c = form
    for i, j in product(range(10), repeat=2):
        v = a*i*i + b*i*j + c*j*j
        if gcd(v, 2*d) == 1:
            return v
    raise ArithmeticError(("no test value", d, form))


def round_coeffs(values):
    coeffs = [x.unique_fmpz() for x in values]
    check(None not in coeffs, "coefficient precision")
    return fmpz_poly(coeffs)


def class_data():
    fields, norms, relative = {}, {}, {}
    ctx.prec = 2304
    for d in range(3, 7393):
        if d % 4 not in (0, 3):
            continue
        forms = elementary_forms(d)
        h = len(forms)
        if h < 2:
            continue
        H = fmpz_poly.hilbert_class_poly(-d)
        check(H.degree() == h and H.factor() == (1, [(H, 1)]), ("irreducibility", d))
        norms[d] = {int(p): int(v) for p, v in abs(H[0]).factor()}
        check(prod(p**v for p, v in norms[d].items()) == abs(H[0]) and
              all(fmpz(p).is_prime() for p in norms[d]), ("norm", d))
        fields[d] = {1, *labels(d)}
        check(len(fields[d]) == h, ("genus count", d))
        roots = [(acb(-b, arb(d).sqrt()) / (2*a)).modular_j() for a, b, _ in forms]
        values = [represented(d, form) for form in forms]
        for a in fields[d] - {1}:
            # Genus characters suggest a partition. The exact product identity
            # below independently certifies every quadratic subfield and norm.
            groups = {1: [], -1: []}
            for r, v in zip(roots, values):
                groups[int(fmpz(disc(a)).jacobi(v))].append(r)
            plus, minus = [acb_poly.from_roots(g) for g in groups.values()]
            check(plus.degree() == minus.degree() == h//2, ("partition", d, a))
            A = round_coeffs((plus[i]+minus[i]).real for i in range(h//2+1))
            B = round_coeffs((plus[i]-minus[i]).real / arb(a).sqrt()
                             for i in range(h//2+1))
            check(A.degree() == h//2 and A[h//2] == 2 and B and B.degree() < h//2
                  and A*A-a*B*B == 4*H and H.gcd(B) == 1, ("quadratic split", d, a))
            # The displayed factorization gives sqrt(a) = +/- A(x)/B(x).
            # Its factor of degree h/2 gives twice the relative norm up to sign.
            x, y = int(A[0]), abs(int(B[0]))
            check(x*x-a*y*y == 4*H[0], ("relative norm", d, a))
            relative[d, a] = (x, y)
            if h == 2:
                # The principal root has larger absolute value.
                check(forms[0][0] == 1 and abs(roots[0]) > abs(roots[1]), ("principal", d))
                relative[d, a] = (-x, -y if x > 0 else y)
    check(len(fields) == 88 and len(relative) == 338, "enumeration")
    return fields, norms, relative


def fix(fixed, d, a):
    # Multiply squareclasses and close the current subgroup.
    fixed[d].update({a*b//gcd(a, b)**2 for b in fixed[d]})


def pending(fields, fixed):
    rows = defaultdict(list)
    for d in fields:
        check(fixed[d] <= fields[d], ("squareclasses", d))
        for a in fields[d] - fixed[d]:
            rows[a].append(d)
    return dict(rows)


def peel(fields, norms, fixed):
    rounds = []
    while True:
        moves = []
        for a, rows in pending(fields, fixed).items():
            for d in rows:
                for p, v in norms[d].items():
                    if v % 2 and disc(a) % p and all(p not in norms[j] for j in rows if j != d):
                        # Unramified + odd norm valuation forces splitting and
                        # different valuations at the two primes of Q(sqrt(a)).
                        moves.append((d, a))
                        break
        if not moves:
            break
        rounds.append(len(moves))
        for d, a in moves:
            fix(fixed, d, a)
    check(rounds == [225, 35, 9, 4], ("valuation rounds", rounds))
    print("Odd-valuation certificates per round", rounds)


def multiply(a, x, y):
    return x[0]*y[0]+a*x[1]*y[1], x[0]*y[1]+x[1]*y[0]


def power(a, x, n):
    check(n >= 0, "negative power")
    z = (1, 0)
    while n:
        if n & 1:
            z = multiply(a, z, x)
        x = multiply(a, x, x)
        n //= 2
    return z


def conjugate(x):
    return x[0], -x[1]


def difference(a, p, xy, v):
    """Difference of the two valuations of M=(x+y*sqrt(a))/2 over p."""
    if not v:
        return 0
    x, y = xy
    # At 2 use the integral generator (1+sqrt(a))/2.
    if p == 2:
        check(a % 8 == 1 and (x-y) % 2 == 0, ("dyadic basis", a))
        x = (x-y)//2
        b, c = 1, (a-1)//4
    else:
        b, c = 0, a
    t, modulus = 0, 1
    for _ in range(v+1):
        t = next(u for u in range(t, t+modulus*p, modulus)
                 if (u*u-b*u-c) % (modulus*p) == 0)
        modulus *= p
    check((2*t-b) % p, ("simple root", a, p))
    k = 0
    while k <= v and (x+y*t) % (p**(k+1)) == 0:
        k += 1
    check(k <= v, ("valuation precision", a, p))
    return 2*k-v


def independent(a, primes, rows, norms, relative):
    V = fmpz_mat([[difference(a, p, relative[d, a], norms[d].get(p, 0))
                   for d in rows] for p in primes])
    ker, nullity = V.nullspace()
    check(nullity == len(rows)-V.rank() <= 1, ("valuation rank", a))
    witness = []
    if nullity:
        witness = [int(ker[i, 0]) for i in range(len(rows))]
        g = gcd(*witness)
        witness = [v//g for v in witness]
        check(not any(V*fmpz_mat(len(rows), 1, witness)), ("kernel", a))
        z = (1, 0)
        for d, e in zip(rows, witness):
            x = relative[d, a]
            z = multiply(a, z, power(a, x if e >= 0 else conjugate(x), abs(e)))
        # If any multiple gives a relation, z/z' is a real root of unity.
        # Neither +1 nor -1 is possible when both coefficients are nonzero.
        check(z[0] and z[1], ("unit test", a))
    print(f"a={a}, d={rows}, p={primes}, rank={V.rank()}, kernel={witness}")


# For the principal root write x/x' = (-1)^s epsilon^(2u)
#   * product (pi_p / pi_p')^(3v_p), p=11,29,41.
# Here epsilon=(1+sqrt(5))/2 and pi_p=(t_p+sqrt(5))/2, t_p=7,11,13.
# Columns are v_11, v_29, v_41, u, s.
TABLE = {
    15:  (-1,  0,  0,  8, 1),
    20:  ( 1,  0,  0,  6, 1),
    35:  ( 0,  0,  0, 12, 1),
    40:  ( 0,  1,  0,  9, 0),
    60:  ( 0, -1, -1, 19, 0),
    75:  (-1,  0,  0, 21, 0),
    115: ( 1,  0,  0, 27, 0),
    235: ( 0,  0,  1, 39, 0),
}


def residual(relative):
    for d, (v, w, z, u, s) in TABLE.items():
        x = relative[d, 5]
        num = power(5, (1, 1), 2*u)
        den = ((-1)**s * 4**u, 0)
        for t, p, e in zip([7, 11, 13], [11, 29, 41], [v, w, z]):
            check(t*t-5 == 4*p, ("prime generator", p))
            pi = power(5, (t, -1 if e < 0 else 1), 3*abs(e))
            num = multiply(5, num, pi)
            den = multiply(5, den, conjugate(pi))
        check(multiply(5, x, den) == multiply(5, conjugate(x), num), ("ratio", d))

    # Residual rationality requires the first four dot products to vanish
    # and the last to be even. Discriminants -15 and -60 share their CM field.
    cases = []
    for vec in product(range(-2, 3), repeat=len(TABLE)):
        if not any(vec) or (vec[0] and vec[4]):
            continue
        sums = [sum(x*y for x, y in zip(vec, row)) for row in zip(*TABLE.values())]
        check(any(sums[:4]), ("small exponent relation", vec))
    for vec in [(3, -3, -2, 0, 0, -3, 3, 0), (0, 0, 4, 0, 0, -1, -1, 0)]:
        sums = [sum(x*y for x, y in zip(vec, row)) for row in zip(*TABLE.values())]
        check(not any(sums[:4]) and sums[4] % 2 == 0, ("exception", vec))
        cases.append(vec)
    print("Verified the eight residual rows and rational product examples", cases)


def independence(norms):
    """Test actual relations up to torsion, allowing either conjugate."""
    primes = [2, 3, 5, 11, 29, 41]
    check(set().union(*(norms[d] for d in TABLE)) == set(primes), "norm support")
    N = fmpz_mat([[norms[d].get(p, 0) for d in TABLE] for p in primes])
    check(N.rank() == 6, "norm rank")
    units = [r[3] for r in TABLE.values()]
    for absent, kernel in [
        (15, [0, 2, 0, -2, 2, 3, -1, -2]),
        (60, [2, 0, 2, 0, 0, 3, -5, 0]),
    ]:
        i = list(TABLE).index(absent)
        constrained = fmpz_mat(N.tolist()+[[int(j == i) for j in range(8)]])
        check(constrained.rank() == 7 and not any(constrained*fmpz_mat(8, 1, kernel)),
              ("norm kernel", absent))
        weights = [abs(u*k) for u, k in zip(units, kernel) if k]
        check(all(sum(s*w for s, w in zip(signs, weights)) != 0
                  for signs in product((-1, 1), repeat=len(weights))),
              ("unit cancellation", absent))
        print("Absent", absent, "unit weights", weights)


def main():
    fields, norms, relative = class_data()
    classes, chars = census()
    check(fields == {d: {1} | chars[d] for d in classes}, "independent genus lists")
    print("Verified 88 elementary discriminants and 338 quadratic factors.")
    fixed = {d: {1} for d in fields}
    peel(fields, norms, fixed)
    for a, primes in [(3, [11, 23]), (17, [2]), (10, [41, 89]), (2, [17, 23, 41, 89])]:
        rows = pending(fields, fixed)[a]
        independent(a, primes, rows, norms, relative)
        for d in rows:
            fix(fixed, d, a)
    check(pending(fields, fixed) == {5: list(TABLE)}, "residual columns")
    check(all(fields[d] == {1, 5} for d in TABLE), "residual fields")
    residual(relative)
    independence(norms)
    print("All checks passed.")


if __name__ == "__main__":
    main()
