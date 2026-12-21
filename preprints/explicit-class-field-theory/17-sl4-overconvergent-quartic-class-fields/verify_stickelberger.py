#!/usr/bin/env python3
"""Check the Stickelberger calculations of Paper 17, independently of the periods.

Requires python-flint. Run with python3 -B verify_stickelberger.py.
All transcendental operations use directed Arb/Acb enclosures. The analytic
error estimates and class-number rounding argument are in stickelberger.tex.
"""

from itertools import permutations, product
from math import isqrt, prod
from pathlib import Path
from runpy import run_path

import flint
from flint import acb, arb, ctx, fmpz_poly, nmod_poly


BASE = run_path(str(Path(__file__).with_name("verify_paper17.py")))
# The first four units use the benchmark generators, including alpha for D99584.
# Minimal polynomials are in descending order. Elements use ascending powers.
EXTRA = (
    ("D123968", [1, -2, -10, -4, 2], [10, -1, 0, 0], [2, 9, 2, -1]),
    ("D640256", [1, 0, -12, -4, 2], [4, -1, 0, 0], [2, 13, 0, -1]),
)
# D_K, Nf, number of primes in the Minkowski search, 3(u+1/u), L(0,chi).
EXPECTED = {
    "D16448":  (16448, 4, 4, [-2, 10, 5, -2], 4),
    "D99584":  (6224, 16, 3, [0, 8, 2, -1], 4),
    "D80672":  (80672, 4, 9, [2, -6, -2, 1], 4),
    "D50432":  (50432, 4, 7, [-5, -2, 1, 0], 4),
    "D123968": (123968, 4, 7, [4, -1, 0, 0], 8),
    "D640256": (640256, 4, 22, [-2, -1, 0, 0], 24),
}
# Squarefree representative of D_K, Re and Im of Res(f, A+iB), sextic power t.
FROBENIUS = {
    "D16448":  (257, 0, 72, 1),
    "D99584":  (389, 0, 144, 1),
    "D80672":  (5042, 0, -1152, 1),
    "D50432":  (197, 0, -72, 1),
    "D123968": (1937, 8496, -8496, 2),
    "D640256": (2501, 720, 720, 2),
}
N = 16384
INVERSE_STEP = 8
LAST = 256


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def verify_field(poly, disc):
    """Check irreducibility, S4, signature, maximality and the dyadic places."""
    _, b, c, d, e = poly
    f = fmpz_poly(poly[::-1])
    require(f.resultant(f.derivative()) == disc, "discriminant")
    require(BASE["sturm_total_real_roots"](flint, poly[::-1]) == 4, "signature")
    require(nmod_poly(poly[::-1], 3).factor()[1][0][0].degree() == 4, "inertness")
    g = fmpz_poly([4*c*e - b*b*e - d*d, b*d - 4*e, -c, 1])
    require(g.factor()[1][0][0].degree() == 3 and isqrt(disc)**2 != disc, "S4")
    require(all(j == 1 for p, j in BASE["factor_int"](disc).items() if p != "2"),
            "squarefree odd discriminant part")
    conductor, signs = 1, []
    for factor, ram in nmod_poly(poly[::-1], 2).factor()[1]:
        require(factor.degree() == 1 and ram in (2, 4), "dyadic factorization")
        r = int(factor[0])
        require(int(f(r)) % 4 == 2, "Dedekind index criterion")
        data = BASE["certify_local_dyadic_conductor_K_i"](
            flint, poly, [-r, 1, 0, 0], ram)
        exponent = data["conductor_exponent"]
        conductor *= 2**exponent
        if not exponent:
            require(data["unramified_splitting"] == "inert", "dyadic Frobenius")
            signs.append(-1)
    return f, conductor, signs


def verify_class_one(f, disc):
    """Find a principal generator for each prime ideal up to Minkowski's bound."""
    bound = isqrt(9*disc)//32
    pending = []
    for p in range(2, bound + 1):
        if BASE["is_prime_int"](p):
            for factor, _ in nmod_poly(f.coeffs(), p).factor()[1]:
                norm = p**factor.degree()
                if norm <= bound:
                    pending.append((p, factor, norm))
    count = len(pending)
    for coeff in product(range(-5, 6), repeat=4):
        if not pending:
            break
        if coeff[::-1] <= (0, 0, 0, 0):
            continue
        a = fmpz_poly(list(coeff))
        norm = abs(int(f.resultant(a)))
        for item in pending[:]:
            p, factor, q = item
            if norm == q and not nmod_poly(a.coeffs(), p) % factor:
                pending.remove(item)
    require(not pending, f"unaccounted prime ideals {pending}")
    return count


def verify_unit(poly, A, B, trace):
    f = fmpz_poly(poly[::-1])
    a, b, t = map(fmpz_poly, (A, B, trace))
    require(not ((a*a + b*b)*t - 6*(a*a - b*b)) % f, "integral trace")
    require(any(x % 3 for x in A) and any(x % 3 for x in trace), "3-adic valuation")


def verify_frobenius(tag, disc, poly, A, B):
    """Verify the discriminant classes and the norm identity in frobenius_plane.tex."""
    squarefree, real, imag, t = FROBENIUS[tag]
    require(prod(int(p) for p, e in BASE["factor_int"](disc).items() if e % 2)
            == squarefree, f"{tag}: field discriminant square class")

    # Compute det(m_A + X m_B) over Z[X] in the original alpha basis.
    # For D99584 the field discriminant above uses the maximal beta order.
    powers = BASE["comp_powers"](flint, poly)
    a, b = (BASE["mul_mat_of_vec"](flint, powers, v) for v in (A, B))
    norm = fmpz_poly()
    for perm in permutations(range(4)):
        inversions = sum(perm[j] > perm[k] for j in range(4) for k in range(j+1, 4))
        term = fmpz_poly([(-1)**inversions])
        for j, k in enumerate(perm):
            term *= fmpz_poly([a[j, k], b[j, k]])
        norm += term
    # Five specializations determine the polynomial of degree at most four.
    f = fmpz_poly(poly[::-1])
    for n in range(5):
        require(norm(n) == f.resultant(fmpz_poly(A) + n*fmpz_poly(B)),
                f"{tag}: resultant at X={n}")
    modulus = fmpz_poly([1, 0, 1])
    r = norm % modulus
    require(r == fmpz_poly([real, imag]), f"{tag}: Gaussian resultant")
    require(r and not (r**t + fmpz_poly([real, -imag])**t) % modulus,
            f"{tag}: w^t = -1")


def coefficients(f, dyadic):
    coeff = [0]*(N + 1)
    coeff[1] = 1
    for p in range(2, N + 1):
        if not BASE["is_prime_int"](p):
            continue
        if p == 2:
            local = [(2, sign) for sign in dyadic]
        else:
            local = []
            for factor, _ in nmod_poly(f.coeffs(), p).factor()[1]:
                q = p**factor.degree()
                local.append((q, 1 if q % 4 == 1 else -1))
        for q, sign in local:
            for n in range(1, N//q + 1):
                coeff[n*q] += sign*coeff[n]
    return coeff


def error_budget():
    """Bounds for the Dirichlet series, trapezoidal rule and sample tails."""
    pi = arb.pi()
    h = arb(1)/INVERSE_STEP
    require((pi/8).cos() > arb(9)/10, "gamma rotation")
    require(720*(arb(10)/9)**7 < 1600, "gamma majorant")
    series = arb(170)**13 * 1600**4 * 16 * (8/pi) / (2*pi**3*N**11)
    M = 10**14
    require(170**4 * 6**4 * 16 * 2 < M, "strip bound")
    trapezoid = 2*M*(4/pi) / ((2*pi/h).exp()-1) / (2*pi**3)
    sample = 2*h*M*(-pi*h*LAST/2).exp() / ((pi*h/2).exp()-1) / (2*pi**3)
    total = series + trapezoid + sample
    require(total < arb(1)/10000, "analytic error bound")
    return total


def special(coeff, conductor):
    """Trapezoid sum at s = 3 + ik/8, pairing conjugate terms."""
    A = arb(conductor).sqrt()/arb.pi()**2
    require(1 < A < 170, "conductor range")
    terms = []
    for n, value in enumerate(coeff):
        if value:
            r = A/n
            terms.append([acb(value*r**3), acb(0, r.log()/INVERSE_STEP).exp()])
    result = arb(0)
    for k in range(LAST + 1):
        s = acb(3, arb(k)/INVERSE_STEP)
        z = sum(t[0] for t in terms)
        z *= ((s+1)/2).gamma()**4 * (1/s + 1/(s-1))
        result += z.real*(1 if k == 0 else 2)
        for t in terms:
            t[0] *= t[1]
    return result / (2*arb.pi()**3*INVERSE_STEP)


def main():
    fields = {cfg["tag"]: (cfg["poly"], cfg["expected_max_order_poly"],
                           cfg["A_u"], cfg["B_u"])
              for cfg in BASE["BENCHMARK_FIELDS"]}
    for tag, poly, a, b in EXTRA:
        fields[tag] = (poly, poly, a, b)
    require(fields.keys() == EXPECTED.keys() == FROBENIUS.keys(), "field list")
    require(len({v[0] for v in FROBENIUS.values()}) == len(fields),
            "distinct discriminant square classes")
    with ctx.workprec(120):
        error = error_budget()
        for tag, (poly, max_poly, a, b) in fields.items():
            disc, norm, count, trace, L = EXPECTED[tag]
            f, conductor, dyadic = verify_field(max_poly, disc)
            require(conductor == norm, "conductor norm")
            require(dyadic == ([-1] if tag == "D80672" else []), "Euler factor at 2")
            if tag == "D99584":
                # alpha = beta - 4 + 1/beta, with beta = alpha^2/2.
                x = fmpz_poly([0, 1])
                alpha = x - 4 + (-x**3 + 10*x*x - 18*x + 8)
                require(not (alpha**2 - 2*x) % f and not fmpz_poly(poly[::-1])(alpha) % f,
                        "change of generator")
            else:
                require(poly == max_poly, "unexpected generator")
            require(verify_class_one(f, disc) == count, "Minkowski prime count")
            verify_unit(poly, a, b, trace)
            verify_frobenius(tag, disc, poly, a, b)
            primes = ((7, 11) if tag in ("D80672", "D50432") else
                      (11, 17) if tag == "D123968" else (5,))
            require(all(any(f(r) % p == 0 for r in range(p)) for p in primes),
                    "degree-one smoothing primes")
            result = special(coefficients(f, dyadic), disc*norm)
            require(abs(result - L) + error < arb(1)/1000, "special value")
            print(f"{tag}: D_K Nf={disc*norm}, L(0)={L}, h(E)={L//2}, exponent={2*L}")


if __name__ == "__main__":
    main()
