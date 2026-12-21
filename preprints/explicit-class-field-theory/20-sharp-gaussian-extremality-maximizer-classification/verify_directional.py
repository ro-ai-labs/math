#!/usr/bin/env python3
"""Paper 20 directional formula and the extension at one prime above five.

Use the independent matrix evaluator and centered fundamental square from
verify_paper20. The census compares integers scaled by 20.
Use --modulus R S for the unscaled maximum at c = R + S*i.
"""

import argparse

from verify_multiples import lower_bound
from verify_paper20 import (
    IndepGaussianEngine,
    _indep_centered_square_residues,
    _indep_egcd,
    _indep_s5_tags,
    require,
    verify_zero_assert_and_float_ast,
)

# z, inverse flag, A, B and offsets for u = 1,2,3,4 in 20 K = A(r-1)+Bs+j.
ROWS = (
    ((1, 2), False, 4, -2, (0, 16, 12, -12)),
    ((1, 2), True, 4, -2, (0, 16, -8, 8)),
    ((2, -1), False, -3, -1, (0, -12, 16, 4)),
    ((-2, 1), True, -3, -1, (0, -12, -4, -16)),
    ((2, -1), True, -1, 3, (0, -4, 12, 8)),
    ((-2, 1), False, -1, 3, (0, -4, -8, -12)),
    ((-1, -2), False, 0, 0, (0, 0, -20, 20)),
    ((-1, -2), True, 0, 0, (0, 0, 0, 0)),
)

# Conjugate first, if needed, so that 1+2i is invertible.
EXCEPTIONS = {(-9, -2): -2, (-19, -12): -4}


def row_values(r, s):
    u = (r + 2 * s) % 5
    require(u != 0, f"Unavailable prime at {(r, s)}")
    return [a * (r - 1) + b * s + offsets[u - 1] for _, _, a, b, offsets in ROWS]


def check_rows(engine):
    """Three evaluations determine each affine progression."""
    for j in range(4):
        for i, (z, inv, _, _, _) in enumerate(ROWS):
            x, y = z
            a, b = 2 * x - 2 * y, 2 * x + 2 * y
            for dr, ds in ((0, 0), (a, b), (-b, a)):
                c = 1 + 2 * j + dr, 2 * j + ds
                k = z
                if inv:
                    (g, h), (p, q), _ = _indep_egcd(z, c)
                    require(g * g + h * h == 1, f"Nonunit at {z}, {c}")
                    k = p * g + q * h, q * g - p * h
                value = engine.eval_k_plus_full_matrix(k, c)
                require(
                    value is not None and 20 * value == row_values(*c)[i],
                    f"Row {i}, modulus {c}, representative {k}, got {value}",
                )


def directional_value(r, s):
    """Return 20 M₂. The case where both primes divide c is outside the formula."""
    n = r * r + s * s
    require(n > 5 and s % 2 == 0 and (r - s - 1) % 4 == 0, "Invalid primary modulus")
    base = 5 * (abs(s) + s % 4)
    if n % 5:
        if n == 29:
            return base
        return max(base, *(abs(v) for y in (s, -s) for v in row_values(r, y)[:2]))
    if (r + 2 * s) % 5 == 0:
        s = -s
    require((r + 2 * s) % 5 != 0, "Both primes above five divide this modulus")
    q = max(base, *map(abs, row_values(r, s)[:4]))
    return q + (20 if (r, s) in EXCEPTIONS else 0)


def census(engine, coprime):
    moduli = units = outside = 0
    exceptional = set()
    for r in range(-89, 90, 2):
        for s in range(-88, 89, 2):
            n = r * r + s * s
            if (r - s - 1) % 4 or not 5 < n < 8100:
                continue
            if coprime:
                if n % 5 == 0:
                    continue
            elif (r - 2 * s) % 5 or (r + 2 * s) % 5 == 0:
                continue
            c = r, s
            moduli += 1
            predicted = directional_value(r, s)
            require(predicted == directional_value(r, -s), f"Conjugation at {c}")
            best = -1
            for k in _indep_centered_square_residues(r, s):
                v = engine.eval_k_plus_full_matrix(k, c)
                if v is None:
                    continue
                units += 1
                if _indep_s5_tags(k, c):
                    continue
                outside += 1
                best = max(best, 20 * abs(v))
            require(best == predicted, f"At {c}, observed {best}, predicted {predicted}")
            if c in EXCEPTIONS:
                v = engine.eval_k_plus_full_matrix((0, 3), c)
                require(
                    v == EXCEPTIONS[c] and 20 * abs(v) == best and not _indep_s5_tags((0, 3), c),
                    f"Bad exceptional witness at {c}",
                )
                exceptional.add(c)
            if n == 29:
                z = (1, 2 if s > 0 else -2)
                require(
                    _indep_s5_tags(z, c) and 20 * abs(engine.eval_k_plus_full_matrix(z, c)) > best,
                    f"Missing collision at {c}",
                )
    if coprime:
        require((moduli, units) == (2037, 7943664), "Incomplete coprime census")
    else:
        require(moduli == 506 and exceptional == set(EXCEPTIONS), "Incomplete one-prime census")
    print(
        f"{'Coprime' if coprime else 'One prime'}: {moduli} moduli, {units:,} units, "
        f"{outside:,} outside S5. Every maximum agrees."
    )


def maximum_outside_five(r: int, s: int) -> int:
    """Return M2 at any primary c = r+s*i of norm greater than five."""
    if s % 2 or (r - s - 1) % 4 or r * r + s * s <= 5:
        raise ValueError("Expected s even, r-s = 1 mod 4, and r^2+s^2 > 5.")
    if r % 5 == s % 5 == 0:
        return lower_bound(IndepGaussianEngine(), r, s)
    scaled = directional_value(r, s)
    require(scaled % 20 == 0, "Nonintegral maximum")
    return scaled // 20


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        "--modulus", nargs=2, type=int, metavar=("R", "S"), help="Compute M2 for R+S*i."
    )
    mode.add_argument(
        "--coprime", action="store_true", help="Also replay the coprime range below norm 8100."
    )
    args = parser.parse_args()
    if args.modulus is not None:
        try:
            print(maximum_outside_five(*args.modulus))
        except ValueError as exc:
            parser.error(str(exc))
        return
    verify_zero_assert_and_float_ast()
    engine = IndepGaussianEngine()
    check_rows(engine)
    census(engine, False)
    if args.coprime:
        census(engine, True)


if __name__ == "__main__":
    main()
