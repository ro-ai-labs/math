"""Lower bounds for the Paper 07 span from reduction of integral cusp jets.

The rows are the same integral jets as in modular_jets.expansion_matrix.
A nonzero minor over a prime field stays nonzero over Q. Consequently
the modular rank is a lower bound for dim A_p and the difference from
the Riemann-Roch dimension is an upper bound for the deficit.

The optional compact mode uses a submatrix of these jets. It can only
weaken the lower bound. No assumption on which rows span is needed.
"""
import argparse

from flint import nmod_mat, nmod_poly
from sympy import isprime


DEFAULT_MODULUS = 65521
DEFAULT_MEMORY_MIB = 512


def jet_matrix(p, modulus=DEFAULT_MODULUS, *, memory_mib=DEFAULT_MEMORY_MIB, compact=False):
    """Reduce the integral jet matrix at level p modulo a prime away from 2p."""
    if p < 5 or not isprime(p):
        raise ValueError("Expected a prime level at least five")
    if modulus < 3 or modulus == p or not isprime(modulus) or modulus >= 2**63:
        raise ValueError("Expected an odd prime modulus below 2^63 different from p")
    h = (p - 1)//2
    m = h*(h - 1)
    rows, length = m, m//2 + 1
    if compact:
        dim = (p*p - 1)//12
        rows, length = min(m, dim + 2*h), min(length, dim + 8)
    # Allow for four word matrices covering input, rank copy and workspace.
    # This guards allocation sizes. The OS may report a different peak.
    estimate = 32 * (rows + h + 8) * (length + h)
    if estimate > memory_mib * 2**20:
        raise MemoryError(f"Jet array work estimate exceeds {memory_mib} MiB at p={p}")

    z = []
    for j in range(1, h + 1):
        a = [2*j - p] + [0]*(length + h - 1)
        for residue, scale in ((j, -2*p), (p - j, 2*p)):
            for r in range(residue, len(a), p):
                for n in range(r, len(a), r):
                    a[n] += scale
        z.append(nmod_poly(a, modulus))

    result = nmod_mat(rows, length, modulus)
    row = 0
    unit = pow(2*p, -1, modulus)
    for i in range(2, h + 1):
        den = z[i - 2] + (z[i] if i < h else -z[-1]) - 2*z[i - 1]
        if not den.truncate(i - 1).is_zero() or int(den[i - 1]) != -2*p % modulus:
            raise ArithmeticError(f"Bad leading term at p={p}, i={i}")
        # Factor 2p t^(i-1). The remaining integral series starts with -1.
        shifted = den.right_shift(i - 1) * unit
        offset = h - i
        count = length - offset
        inverse = shifted.inverse_series_trunc(count)
        if not shifted.mul_low(inverse, count).is_one():
            raise ArithmeticError(f"Bad reciprocal at p={p}, i={i}")
        for j, numerator in enumerate(z):
            # Spread the selected rows across both indices. Multiplication
            # by 2h-1 is a permutation since (2h-1)^2 = 4m+1.
            if compact and ((i - 2)*h + j)*(2*h - 1) % m >= rows:
                continue
            jet = inverse.mul_low(numerator, count)
            for k, coeff in enumerate(jet.coeffs(), offset):
                result[row, k] = coeff
            row += 1
    if row != rows:
        raise ArithmeticError("Unexpected number of jet rows")
    return result


def jet_bound(p, modulus=DEFAULT_MODULUS, *, memory_mib=DEFAULT_MEMORY_MIB, compact=False):
    """Return one certified modular lower bound, without assuming equality over Q."""
    jets = jet_matrix(p, modulus, memory_mib=memory_mib, compact=compact)
    rank = jets.rank()
    dimension = (p*p - 1)//12
    if not 0 < rank <= dimension:
        raise ArithmeticError(f"Rank outside Riemann-Roch bounds for p={p}")
    return {"p": p, "modulus": modulus, "entries": jets.nrows(), "jet_length": jets.ncols(),
            "dimension": dimension, "rank_lower": rank, "deficit_upper": dimension - rank}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("primes", type=int, nargs="+")
    parser.add_argument("--modulus", type=int, default=DEFAULT_MODULUS)
    parser.add_argument("--memory-mib", type=int, default=DEFAULT_MEMORY_MIB)
    parser.add_argument("--compact", action="store_true", help="use a smaller submatrix")
    args = parser.parse_args()
    for i, p in enumerate(args.primes):
        row = jet_bound(p, args.modulus, memory_mib=args.memory_mib, compact=args.compact)
        if i == 0:
            print(*row.keys())
        print(*row.values(), flush=True)


if __name__ == "__main__":
    main()
