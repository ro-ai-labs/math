"""Recompute the orders of the canonical period-six gamma units from the series."""
from argparse import ArgumentParser
from os import cpu_count

from flint import ctx

from anchor6 import anchor_lattice, smooth_pure
from descend6 import Q, analytic, candidate
from orders6 import mixed_orders
from pure6_analytic import pure_approx
from verify_pure6 import CHARTS, pure_tables


def pure_orders(U, X):
    for m in CHARTS:
        keys, anchors, x = pure_tables(U, X, m)
        smooth_pure(m, keys, x)
        correlations = [candidate([x**r]+anchors, real_factor=(Q-1)**2)
                        for r in (1, 3, 5)]
        anchor_lattice(m, keys, anchors, correlations)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=min(8, cpu_count() or 1))
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    with ctx.workprec(384):
        ctx.threads = min(4, args.jobs)
        U = analytic()
        pure_orders(U, pure_approx(U, jobs=args.jobs))
        mixed_orders(U)
    print("PASS period-six orders")


if __name__ == "__main__":
    main()
