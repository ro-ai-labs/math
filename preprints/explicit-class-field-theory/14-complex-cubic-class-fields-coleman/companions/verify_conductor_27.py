"""Certify saturation of the six new relative units at conductor 27.

Run python3 -B verify_conductor_27.py in Paper 14's companions directory
with python-flint 0.9.0. Supply --paper-dir if the file is stored elsewhere.
The proof of the preceding conductor-9 index is separate (verify_relative_index.gp).
"""

from argparse import ArgumentParser
from math import isqrt
from pathlib import Path
import sys

from flint import arb, ctx, fmpz, fmpz_poly, nmod_poly


BOUND = 12_000_000


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def verify_inputs(paper_dir):
    sys.path[:0] = [str(paper_dir / "companions"), str(paper_dir / "src")]
    import verify_deg162_and_coleman41 as tables
    from verify_unit_determinants import check

    ctx.prec = 576
    t3, b3 = tables.T3_D31, tables.b3_D31
    t9, b9 = tables.T9_D31, tables.b9_D31
    # These require the Pell identities over Z and strict real-ball bounds
    # 138.36 < D_3 < 138.37 and 1.2556e13 < D_9 < 1.2557e13.
    check(3, t3, b3)
    check(9, t9, b9)

    def numerator(trace, b, m):
        return tables.vec_to_triples(trace, m), tables.vec_to_triples(b, m)

    g = tables.minpoly_w(9)
    w = fmpz_poly([0, 1])

    def substitute(pair, z):
        return tuple(tables.e_compose(part, z, g) for part in pair)

    y = numerator(t9, b9, 9)
    target = substitute(numerator(t3, b3, 3), w**3 - 3 * w)
    product = y
    z = w
    for j in range(1, 10):
        z = (z**2 - 2) % g
        if j in (3, 6):
            product = tables.h_mul(product, substitute(y, z), g)
    require(z == w, "cyclic substitution")
    signs = [s for s in (1, -1) if all(
        a == 4 * s * b for left, right in zip(product, target)
        for a, b in zip(left, right))]
    require(signs == [-1], "norm to conductor 9")
    print(f"N(V_2) = {signs[0]} * V_1", flush=True)

    # Real bounds in the packing argument. The integral arithmetic below
    # uses no logarithms or numerical metrics after these checks.
    require(3**24 * 11**9 > 2**54 * arb(10).exp(), "short unit bound")
    require(arb(3).sqrt()**3 * (12557 * 10**9) * 100 < 480_000_000_000 * 13836,
            "upper bound on the covolume")
    require(arb.pi()**3 > 30, "volume of the six-ball")
    require(480_000_000_000 * 64 == BOUND * 5 * 80**3, "index bound")
    return t9, b9


def relevant_primes():
    """Yield p with p^f <= BOUND, where f is the degree in Phi_9 mod p."""
    sieve = bytearray(b"\x01") * (BOUND + 1)
    for i in range(2, isqrt(BOUND) + 1):
        if sieve[i]:
            sieve[i * i::i] = bytes((BOUND - i * i) // i + 1)
    for p in range(2, BOUND + 1):
        if not sieve[p]:
            continue
        degree = 1 if p == 3 else next(
            d for d in (1, 2, 3, 6) if pow(p, d, 9) == 1)
        if p**degree <= BOUND:
            yield p, degree


def relations(p, degree):
    """One generator per minimal nonzero submodule, including p=3."""
    x = nmod_poly([0, 1], p)
    phi = x**6 + x**3 + 1
    _, factors = phi.factor()
    product = nmod_poly([1], p)
    rows = []
    for factor, exponent in factors:
        require(factor.degree() == degree and int(factor[degree]) == 1,
                f"factor degree or leading coefficient at {p}")
        product *= factor**exponent
        quotient, remainder = divmod(x**9 - 1, factor)
        require(not remainder, f"factor division at {p}")
        rows.append(tuple(map(int, quotient.coeffs())))
    require(product == phi and len(set(rows)) == (1 if p == 3 else 6 // degree),
            f"incomplete factorization at {p}")
    return rows


def embeddings(p):
    """Construct simple roots giving maps to Q_ell, reduced modulo ell."""
    for k in range(1, 100_001):
        ell = 27 * p * k + 1
        if ell % 4 != 3 or not fmpz(ell).is_prime():
            continue
        x = nmod_poly([0, 1], ell)
        for t in sorted(int(root) for root, _ in (x**3 + x - 1).roots()):
            d = pow(-2 - t, (ell + 1) // 4, ell)
            if not d or (d*d + 2 + t) % ell:
                continue
            require((t**3 + t - 1) % ell == 0 and (3*t*t + 1) % ell != 0,
                    "simple cubic root")
            for base in range(2, ell):
                z = pow(base, (ell - 1) // 27, ell)
                if pow(z, 9, ell) != 1:
                    break
            require(pow(z, 27, ell) == 1 and pow(z, 9, ell) != 1, "order 27")
            yield ell, t, d, (z + pow(z, -1, ell)) % ell


def residue_values(trace, b, ell, t, d, w):
    """Reduce all nine conjugates of V_2 using the original coefficient tables."""
    nums = [(a + d*c) % ell for a, c in zip(trace, b)]
    coeffs = [(nums[i] + t*nums[i+1] + t*t*nums[i+2]) % ell for i in range(0, 27, 3)]
    result = []
    for _ in range(9):
        val = 0
        for a in reversed(coeffs):
            val = (val*w + a) % ell
        result.append(val * ((ell + 1) // 2) % ell)
        w = (w*w - 2) % ell
    require(all(result), "a unit reduced to zero")
    return result


def power_test(row, residues, ell):
    # Each residue is already raised to (ell-1)/p.
    result = 1
    for exponent, residue in zip(row, residues):
        result = result * pow(residue, exponent, ell) % ell
    return result == 1


def exclude(p, degree, trace, b):
    rows = relations(p, degree)
    for number, (ell, t, d, w) in enumerate(embeddings(p), 1):
        values = residue_values(trace, b, ell, t, d, w)
        residues = [pow(v, (ell - 1) // p, ell) for v in values]
        rows = [row for row in rows if power_test(row, residues, ell)]
        if not rows:
            return number
    raise ArithmeticError(f"unresolved relation at {p}: {rows}")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--paper-dir", type=Path, default=Path(__file__).resolve().parents[1])
    args = parser.parse_args()
    trace, b = verify_inputs(args.paper_dir.resolve())
    counts = {1: 0, 2: 0, 3: 0, 6: 0}
    maps = 0
    for p, degree in relevant_primes():
        maps += exclude(p, degree, trace, b)
        counts[degree] += 1
    total = sum(counts.values())
    require(counts == {1: 131346, 2: 79, 3: 15, 6: 3}, "prime counts")
    print(f"Primes by factor degree: {counts}")
    print(f"Excluded {total} primes using {maps} residue maps.")
    print("PASS. The six norm-kernel generators are saturated.")


if __name__ == "__main__":
    main()
