"""Conductor 81 bounds and finite power-residue sieve for relative_regulator.tex.

Run python3 -B verify_relative_81.py with python-flint 0.9.0. The imported
algebraic unit tables require Python assertions enabled. Lower-layer
saturation and the metric determinant comparison have separate verifiers.
"""

from math import factorial, isqrt, prod
from pathlib import Path
import sys

from flint import arb, ctx, fmpz, fmpz_mpoly_ctx, fmpz_poly, nmod_poly

PAPER = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(PAPER / "companions"), str(PAPER / "src")]
from verify_unit_determinants import check, cubic_root, require
from verify_deg162_and_coleman41 import (
    T9_D31, b9_D31, decompress_T27_b27, e_compose, h_mul, vec_to_triples,
)


INDEX_BOUND = 88 * 10**25
SIEVE_LIMIT = 500_000


def algebraic_inputs():
    """Recheck the Pell identities, determinant intervals and signed norm."""
    trace, coeff, g = decompress_T27_b27()
    check(9, T9_D31, b9_D31)
    check(27, trace, coeff)
    w = fmpz_poly([0, 1])

    def substitute(pair, x):
        return tuple(e_compose(component, x, g) for component in pair)

    high = tuple(vec_to_triples(row, 27) for row in (trace, coeff))
    low = tuple(vec_to_triples(row, 9) for row in (T9_D31, b9_D31))
    target = substitute(low, w**3 - 3*w)
    product = high
    x = w
    for j in range(1, 28):
        x = (x*x - 2) % g
        if j in (9, 18):
            product = h_mul(product, substitute(high, x), g)
    require(x == w, "order of the cyclotomic substitution")
    require(product == tuple([4*c for c in row] for row in target),
            "signed norm from conductor 81 to 27")
    return trace, coeff


def local_inequalities():
    """Prime powers below 487 and admissible cubic units at the linear prime."""
    powers = set()
    for p in range(2, 487):
        if not fmpz(p).is_prime():
            continue
        q = p
        while q < 487:
            if q % 81 in (1, 80):
                powers.add(q)
            q *= p
    require(powers == {163}, "small prime powers")
    require(all((i**3 + i - 1) % 163 for i in range(163)), "inertness at 163")
    require((20**3 + 20 - 1) % 243 == 0 and (1 + 20)//3 == 7, "local root")
    require(3**5 < 487 < 3**6, "valuation bound")

    t = -2 * cubic_root().real
    require(0 < t < 1, "archimedean root")
    q_real = 8**9 / (3**41 * (2 + t)**27)
    for a, k in ((0, 162), (3, 159), (4, 167), (5, 148)):
        residues = [j for j in range(27) if (7**(2*a) * 20**(2*j)) % 81 == 1]
        require(pow(20, 54, 81) == 1 and residues == [k % 27], "local unit norm")
        value = (1 + t)**a * t**k
        require(value <= q_real < value / t**27, f"minimum exponent at a={a}")
        require(3**a * q_real > 487 * value, f"complex lower bound at a={a}")
    print("Cubic norm table verified. Q |b_1|^2 >= 487.")


def triple_identities():
    """Verify the discriminant expansion, critical equation and Euler factors."""
    a, u, z = fmpz_mpoly_ctx.get(("a", "u", "z"), ordering="lex").gens()
    constant = (3-a)**3 * (1+a)
    linear = 2*(a*a + 12*a + 9)
    disc = 27 - 18*(a*a + u) + 8*(a**3 - 3*a*u) - (a*a + u)**2
    require(disc == constant - linear*u - u*u, "negative cubic discriminant")
    # At a positive critical point u = num / den by the first derivative.
    num, den = -a*(3-a)**2, a+6
    require(den**2*constant - 2*den*linear*num - 3*num**2 ==
            4*(3-a)**2*(2*a+3)**2*(5*a+3), "critical equation")

    y = (a, u, -a-u)
    s_half = a*a + a*u + u*u
    correction = z**3 * prod(y)**2
    base = (1 + z*s_half)**2
    require(prod(1+z*r*r for r in y) == base + correction, "first Euler factor")
    require(prod(1+z*(y[i]-y[i-1])**2 for i in range(3)) ==
            base*(1+4*z*s_half) - 27*correction, "second Euler factor")


def real_inequalities():
    """Check all the numerical margins in the bound on the norm kernel."""
    pi = arb.pi()
    require(432**2 < 5 * (25*8)**2, "unit-circle triple")
    require(729/(4*pi**2) < 19 and 19 < 2*13 and 19 < 9*13,
            "at most one exceptional Euler factor")
    require((27 + 39)**2 * 117 == 121 * 4*27*39, "Euler factor correction")
    r = (arb(729)/18).sqrt()
    upper = arb(121)/117 * (64 * (r/4).cosh()**4 * (r/2).cosh())**9
    ratio = 8**9 * upper**2 / (3**123 * 11**27)
    require(ratio < 480, "joint archimedean estimate")

    covol = 82 * 10**46
    require(arb(3).sqrt()**9 * (73321 * 10**54) < covol * (12556 * 10**9),
            "upper covolume bound")
    bound = covol * 2**9 * factorial(10) / (pi**9 * 729**9)
    require(bound < INDEX_BOUND < SIEVE_LIMIT**5, "index and multiplicity bounds")
    print("Joint upper estimate:", ratio.str(12), "  index bound:", bound.str(12))


def candidate_primes():
    sieve = bytearray(b"\x01") * (SIEVE_LIMIT + 1)
    for p in range(2, isqrt(SIEVE_LIMIT) + 1):
        if sieve[p]:
            sieve[p*p::p] = bytes((SIEVE_LIMIT - p*p)//p + 1)
    for p in range(2, SIEVE_LIMIT + 1):
        if sieve[p]:
            f = 1 if p == 3 else next(i for i in range(1, 19) if pow(p, i, 27) == 1)
            if p**f < INDEX_BOUND:
                yield p, f


def relations(p, f):
    """One relation from each minimal ideal of F_p[X]/Phi_27."""
    x = nmod_poly([0, 1], p)
    phi = x**18 + x**9 + 1
    _, factors = phi.factor()
    product = nmod_poly([1], p)
    rows = []
    for g, exponent in factors:
        require(g.degree() == f and int(g[f]) == 1, f"factor degree at {p}")
        product *= g**exponent
        quotient, remainder = divmod(x**27 - 1, g)
        require(not remainder, f"factor division at {p}")
        rows.append(tuple(map(int, quotient.coeffs())))
    require(product == phi and len(set(rows)) == (1 if p == 3 else 18 // f),
            f"incomplete factorization at {p}")
    return rows


def embeddings(p):
    """Reduce embeddings into Q_ell at primes ell congruent to 1 modulo 81p."""
    for k in range(1, 100_001):
        ell = 81*p*k + 1
        if ell % 4 != 3 or not fmpz(ell).is_prime():
            continue
        x = nmod_poly([0, 1], ell)
        for t in sorted(int(root) for root, _ in (x**3 + x - 1).roots()):
            d = pow(-2 - t, (ell + 1)//4, ell)
            if not d or (d*d + 2 + t) % ell:
                continue
            require((t**3 + t - 1) % ell == 0 and (3*t*t + 1) % ell != 0,
                    "simple cubic root")
            for base in range(2, ell):
                z = pow(base, (ell - 1)//81, ell)
                if pow(z, 27, ell) != 1:
                    break
            require(pow(z, 81, ell) == 1 and pow(z, 27, ell) != 1, "order 81")
            yield ell, t, d, (z + pow(z, -1, ell)) % ell


def residue_values(trace, coeff, ell, t, d, w):
    """All 27 conjugates of V_3 at one reduction map."""
    nums = [(a + d*c) % ell for a, c in zip(trace, coeff)]
    poly = [(nums[i] + t*nums[i+1] + t*t*nums[i+2]) % ell for i in range(0, 81, 3)]
    result = []
    for _ in range(27):
        value = 0
        for a in reversed(poly):
            value = (value*w + a) % ell
        result.append(value * ((ell + 1)//2) % ell)
        w = (w*w - 2) % ell
    require(all(result), "a unit reduced to zero")
    return result


def power_test(row, residues, ell):
    # Residues have already been raised to (ell-1)/p.
    result = 1
    for exponent, residue in zip(row, residues):
        result = result * pow(residue, exponent, ell) % ell
    return result == 1


def exclude(p, f, trace, coeff):
    rows = relations(p, f)
    for number, (ell, t, d, w) in enumerate(embeddings(p), 1):
        values = residue_values(trace, coeff, ell, t, d, w)
        residues = [pow(v, (ell - 1)//p, ell) for v in values]
        rows = [row for row in rows if power_test(row, residues, ell)]
        if not rows:
            return number
    raise ArithmeticError(f"unresolved relation at {p}: {rows}")


def main():
    ctx.prec = 576
    trace, coeff = algebraic_inputs()
    local_inequalities()
    triple_identities()
    real_inequalities()
    counts = {f: 0 for f in (1, 2, 3, 6, 9, 18)}
    maps = 0
    for p, f in candidate_primes():
        maps += exclude(p, f, trace, coeff)
        counts[f] += 1
    require(counts == {1: 2309, 2: 2300, 3: 4588, 6: 376, 9: 52, 18: 5},
            "prime counts")
    print(f"Eligible primes by factor degree: {counts}")
    print(f"PASS. Excluded {sum(counts.values())} eligible primes using {maps} maps.")
    print("Primes above 500000 of factor degree 1, 2 or 3 may remain.")


if __name__ == "__main__":
    main()
