#!/usr/bin/env python3
"""Paper 20. Exact counts above the limiting endpoint in a primary disk.

The formula applies to integer radii R >= 24. Evaluate the small
correction independently, then compare the counts to full enumeration
of the residue classes for every integer radius from 24 through 64.
"""

import argparse
from math import isqrt

from src.certify_paper20 import build_cocycle_engine
from verify_multiples import exact_census
from verify_paper20 import require, verify_zero_assert_and_float_ast


def primary_population(radius: int) -> int:
    """Count c with 5 < N(c) <= R² and c = 1 mod (2+2i)."""
    require(radius >= 24, "Radius must be at least 24")
    # At any fixed even s there is one allowed sign for each odd |r|.
    # Remove c=1 and the two primary elements of norm five.
    return (
        sum(
            (isqrt(radius * radius - s * s) + 1) // 2
            for s in range(-radius + radius % 2, radius + 1, 2)
        )
        - 3
    )


def above_endpoint(radius: int) -> int:
    """Count the parabola region by odd |r| and correct the small disk."""
    require(radius >= 24, "Radius must be at least 24")
    count = 0
    for m in range(1, isqrt(4 * radius + 3) + 1, 2):
        top = isqrt(radius * radius - m * m)
        # |s|=2 mod 4, m²/4 - 1 < |s| <= top.
        bottom = m * m // 4
        count += max(0, (top + 2) // 4 - (bottom + 1) // 4)
    # Both signs of s, minus the two norm-five elements, plus 28 exceptions.
    return 2 * count - 2 + 28


def verify_edge():
    engine = build_cocycle_engine()
    points = []
    extra = set()
    for r in range(-63, 64, 2):
        for s in range(-64, 65, 2):
            n = r * r + s * s
            if (r - s - 1) % 4 or not 5 < n <= 64**2:
                continue
            value, _ = exact_census(engine, r, s)
            above = 16 * value * value > n
            parabola = s % 4 == 2 and r * r < 4 * (abs(s) + 1)
            require(not parabola or above, f"Missing point at {(r, s)}")
            if above and not parabola:
                require(n < 542, f"Unexpected exception at {(r, s)}")
                extra.add((r, s))
            points.append((n, above))
    require(len(extra) == 28, "Incorrect small correction")
    last = {(r, s) for r, s in extra if r * r + s * s == 541}
    require(last == {(-21, -10), (-21, 10)}, "Wrong last exception")
    for radius in range(24, 65):
        disk = [e for n, e in points if n <= radius * radius]
        require(len(disk) == primary_population(radius), f"Wrong population at {radius}")
        require(sum(disk) == above_endpoint(radius), f"Wrong edge count at {radius}")
    print(f"Checked {len(points):,} moduli and {len(extra)} exceptions. All 41 disk counts agree.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--radius", type=int, help="Print exact counts for R >= 24.")
    args = parser.parse_args()
    if args.radius is None:
        verify_zero_assert_and_float_ast()
        verify_edge()
    else:
        if args.radius < 24:
            parser.error("Use an integer radius >= 24.")
        print(f"{above_endpoint(args.radius)} of {primary_population(args.radius)}")


if __name__ == "__main__":
    main()
