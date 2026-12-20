"""Replay the period-six descent and complete normality checks without caches."""
from argparse import ArgumentParser
from os import cpu_count

from flint import ctx

from descend6 import analytic, descend
from normal6 import normality, smooth_normality
from pure6_analytic import pure_approx
from verify_pure6 import verify_pure6


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=min(8, cpu_count() or 1))
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    with ctx.workprec(384):
        ctx.threads = min(4, args.jobs)
        U = analytic()
        descend(U)
        X = pure_approx(U, jobs=args.jobs)
        verify_pure6(U, X)
        normality(U, X)
        smooth_normality(U, X)
    print("PASS period-six descent and normal bases for every power")


if __name__ == "__main__":
    main()
