"""Reproduce the ramified-prime support bounds in Paper 07."""

from math import gcd

from flint import fmpz_mat, nmod_mat

from ecdlp_barriers.fricke_rank import reduced_forms, theta
from ecdlp_barriers.fricke_simultaneous import _hecke, _signed, _trace


def ordered_theta(p, b, stop):
    """Order inverse pairs by T_b theta_j = theta_(j-1) + theta_(j+1)."""
    forms = [q for q in reduced_forms(p) if q[1] > 0]
    h = 2 * len(forms) - 1
    if h not in (5, 7) or b not in (2, 3) or pow(b, (p-1)//2, p) != 1:
        raise ArithmeticError("Expected a split prime and class number 5 or 7")
    # The principal class does not represent b, so either prime over b
    # generates the class group. Identify classes by their initial terms.
    rows = [theta(q, b*p) for q in forms]
    if forms[0][0] != 1 or rows[0][b]:
        raise ArithmeticError("Principal class or generator mismatch")
    index = {tuple(t[:p+1]): i for i, t in enumerate(rows)}
    if len(index) != len(forms):
        raise ArithmeticError("Need more terms to distinguish theta series")
    order = [0]
    while len(order) < len(forms):
        t = rows[order[-1]]
        image = [t[b*n] + (t[n//b] if n % b == 0 else 0) for n in range(p+1)]
        if len(order) == 1:
            if any(x % 2 for x in image):
                raise ArithmeticError("T_b theta_0 should equal 2 theta_1")
            image = [x//2 for x in image]
        else:
            image = [x-y for x, y in zip(image, rows[order[-2]])]
        order.append(index[tuple(image)])
    if len(set(order)) != len(forms):
        raise ArithmeticError("Incomplete class orbit")
    return [theta(forms[i], stop) for i in order]


def multiplication_matrix(blocks, phi):
    """Restriction of scalars in the power basis, with row vectors."""
    d = len(phi)-1
    width = len(blocks[0][0])
    rows = []
    for shift in range(d):
        for coeffs in zip(*blocks):
            v = [[0]*width for _ in range(shift)] + list(coeffs)
            for j in reversed(range(d, len(v))):
                for k, c in enumerate(phi[:-1]):
                    v[j-d+k] = [x-c*y for x, y in zip(v[j-d+k], v[j])]
            rows.append([x for col in v[:d] for x in col])
    return fmpz_mat(rows)


def lift_kernel(matrix):
    vectors, size = matrix.nullspace()
    return fmpz_mat([list(map(int, row[:size])) for row in vectors.tolist()])


def check(p, M, sign, b):
    # M = 1, 2, 3 have no weight-two old contribution in the stated quotient.
    if not ((M == 1 and sign == 0) or (M in (2, 3) and sign in (-1, 1))):
        raise ValueError("Expected M=1 without a sign, or M=2,3 with a sign")
    primes, signs = ((), ()) if M == 1 else ((M,), (sign,))
    bound = (p+1) * (1 if M == 1 else M+1) // 6
    stop = bound**2
    ts = ordered_theta(p, b, stop)
    d = len(ts)-1
    h = 2*d+1
    trace, twice_E = _trace(p, h, stop)
    if twice_E != [x[0]+2*sum(x[1:]) for x in zip(*ts)]:
        raise ArithmeticError("Inconsistent theta normalization")

    def orbit(series):
        row = _signed(series, twice_E, M, primes, signs, stop)
        return [_hecke(row, n, bound) for n in range(1, bound+1) if gcd(n, p*M) == 1]

    w = fmpz_mat(orbit(trace)).rank()
    # Coefficients in ascending powers of X = rho(A) + rho(A)^(-1) - 2.
    polynomials = [[2]+[0]*d, [2, 1]+[0]*(d-1)]
    while len(polynomials) <= d:
        t, u = polynomials[-2:]
        polynomials.append([2*x+y-z for x, y, z in zip(u, [0]+u, t)])
    if any(c[0] != 2 or c[1] != j*j for j, c in enumerate(polynomials)):
        raise ArithmeticError("Wrong class derivative")
    phi = [sum(col) for col in zip(*polynomials[1:])]
    phi[0] += 1
    if phi[0] != h or phi[-1] != 1 or any(c % h for c in phi[:-1]):
        raise ArithmeticError("Uniformizer polynomial is not Eisenstein")

    blocks = [orbit(twice_E)]
    for coeffs in list(zip(*polynomials))[1:]:
        series = [sum(x*y for x, y in zip(coeffs, col)) for col in zip(*ts)]
        blocks.append(orbit(series))
    if sign == 1:
        if any(any(row) for row in blocks[0]):
            raise ArithmeticError("Antisymmetric constant block should vanish")
        blocks = blocks[1:]  # divide by the uniformizer before reducing

    J = multiplication_matrix(blocks, phi)
    mod_h = nmod_mat(J, h)
    height, width = len(blocks[0]), bound
    rows = mod_h.tolist()
    ranks = tuple(nmod_mat([row[:k*width] for row in rows[:k*height]], h).rank()
                  for k in range(1, d+1))
    product = lift_kernel(mod_h.transpose()).transpose() * J * lift_kernel(mod_h)
    if any(int(x) % h for x in product.entries()):
        raise ArithmeticError("Kernel lift failed")
    lifted = ranks[-1] + nmod_mat(product/h, h).rank()
    return w, ranks, lifted, (lifted+d-1)//d


def main():
    cases = {
        (131, 2, -1, 3): (4, (4, 8), 8, 4),
        (151, 3,  1, 2): (8, (6, 12, 19), 21, 7),
        (179, 2, -1, 3): (5, (4, 8), 10, 5),
        (227, 1,  0, 3): (14, (12, 24), 28, 14),
        (251, 2, -1, 3): (8, (7, 14, 21), 24, 8),
    }
    for case, expected in cases.items():
        result = check(*case)
        if result != expected:
            raise ArithmeticError(f"Mismatch for {case}: {result} != {expected}")
        w, ranks, lifted, lower = result
        print(case[:3], "active", w, "ranks", ranks, "lifted", lifted,
              "positive per column at least", lower)


if __name__ == "__main__":
    main()
