"""Reproduce the genus-two first-moment census and distribution figure.

Run python3 trace_statistics.py with Python 3.9+ for the exact checks and CSV.
Add --plot to regenerate the PDF with Matplotlib 3.5 or later.
"""

import argparse
from bisect import bisect_right
from collections import Counter
import csv
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from math import asin, ceil, isqrt, pi, sqrt
from pathlib import Path


PRIME_LIMIT = 5000
PLOT_LOWER_BOUND = 1000


@dataclass(frozen=True)
class TraceCounts:
    prime: int
    bases: tuple[int, int]
    elliptic_trace: int
    traces: Counter[int]
    classes: int
    trace_sum: int

    @property
    def mean(self) -> Fraction:
        return Fraction(self.trace_sum, self.classes)


def split_primes():
    for p in range(13, PRIME_LIMIT + 1, 6):
        if all(p % divisor for divisor in range(5, isqrt(p) + 1, 2)):
            yield p


def require(condition, description):
    if not condition:
        raise RuntimeError(description)


def count_traces(p):
    chi = [-1] * p
    chi[0] = 0
    for x in range(1, p):
        chi[x * x % p] = 1

    cubes = {pow(x, 3, p) for x in range(1, p)}
    sixth_powers = {x * x % p for x in cubes}
    # Keep one representative of each reciprocal pair and retain -1 once.
    scales = sorted(c for c in sixth_powers if c != 1 and c <= pow(c, -1, p))
    b = next(x for x in range(1, p) if x not in cubes)
    bases = (b, b * b % p)
    require(bases[1] not in cubes and bases[0] != bases[1], f"p={p}: noncube bases")

    a = -sum(chi[(pow(x, 3, p) + 1) % p] for x in range(p))
    eta = int(p % 12 == 1)
    denominator = p - 7 + 6 * eta
    numerator = a * a + (2 - 6 * eta) * a + 6 - 2 * p
    require(12 * len(scales) == denominator, f"p={p}: geometric class count")
    require((p - 1 in scales) == bool(eta), f"p={p}: inversion fixed point")

    traces_by_base = []
    for base in bases:
        shifted = [chi[(base + x) % p] for x in range(p)]
        cube_signs = [(u, shifted[u]) for u in cubes]
        traces = []
        for c in scales:
            # There are two points each at x=0 and infinity. Each nonzero
            # cube u has three preimages, each with 1+chi(b+u)*chi(b+cu) points.
            points = 4 + 3 * sum(1 + h * shifted[c * u % p] for u, h in cube_signs)
            trace = p + 1 - points
            require(trace * trace < 4 * p, f"p={p}, b={base}, c={c}: trace bound")
            require(c != p - 1 or trace == -a, f"p={p}, b={base}: fixed-point trace")
            traces.append(trace)
        require(12 * sum(traces) == numerator, f"p={p}, b={base}: first moment")
        mean = Fraction(sum(traces), len(scales))
        require(mean == Fraction(numerator, denominator), f"p={p}, b={base}: class mean")
        require(mean >= -2, f"p={p}, b={base}: nonnegative mean mixed-pair bias")
        require((mean == -2) == (a == (2 if eta else -4)), f"p={p}, b={base}: zero bias")
        traces_by_base.append(traces)

    first, second = traces_by_base
    require(first == second, f"p={p}: classwise base agreement")
    return TraceCounts(p, bases, a, Counter(first), len(scales), sum(first))


@lru_cache(maxsize=None)
def hurwitz(n):
    """H(-n) via reduced positive definite forms, including imprimitive forms."""
    total = Fraction()
    for a in range(1, isqrt(n // 3) + 1):
        for b in range(-a, a + 1):
            c, rem = divmod(n + b * b, 4 * a)
            if rem or a > c or (b < 0 and (abs(b) == a or a == c)):
                continue
            weight = 3 if a == b == c else 2 if not b and a == c else 1
            total += Fraction(1, weight)
    return total


def check_class_numbers(row):
    """Check all trace fibers, the raw Hurwitz moment, and the equality primes."""
    p, a = row.prime, row.elliptic_trace
    eta = int(p % 12 == 1)
    moment = Fraction()
    bound = isqrt(4 * p)
    for s in range(-bound, bound + 1):
        if (s + p + 1) % 12:
            continue
        n = p - (s // 2) ** 2
        # Include n=3 here even though its corrected multiplicity is zero.
        raw = hurwitz(n) + (3 * hurwitz(n // 9) if n % 9 == 0 else 0)
        moment += s * raw
        exceptional = n == 3 * isqrt(n // 3) ** 2
        require(exceptional == (s == -a), f"p={p}, s={s}: CM correction")
        corrected = raw + (eta - Fraction(1, 3)) * exceptional
        require(corrected == 2 * row.traces[s], f"p={p}, s={s}: class number")
    require(all((s + p + 1) % 12 == 0 for s in row.traces), f"p={p}: trace progression")
    require(6 * moment == a * a + 6 - 2 * p, f"p={p}: Hurwitz moment")
    special = any(p - x == 3 * isqrt((p - x) // 3) ** 2 for x in (1, 4))
    require(special == (row.mean == -2), f"p={p}: prime form for equality")


def check_elliptic_weights(row):
    """Compute both subgroup masses directly from all short Weierstrass models."""
    p = row.prime
    squares = {x * x % p for x in range(1, p)}
    chi = [0] + [1 if x in squares else -1 for x in range(1, p)]
    cubes = [x**3 % p for x in range(p)]
    mass = Counter()
    for a in range(p):
        for b in range(p):
            if (4 * a**3 + 27 * b**2) % p == 0:
                continue
            rhs = [(cube + a * x + b) % p for x, cube in enumerate(cubes)]
            if rhs.count(0) != 3:
                continue
            s = sum(chi[y] for y in rhs)  # negative of the elliptic trace
            if (p + 1 + s) % 3:
                continue
            # Four abscissae of the 3-division polynomial with two rational
            # ordinates each are equivalent to full rational 3-torsion.
            roots = sum(chi[y] == 1 and (3*x**4 + 6*a*x*x + 12*b*x - a*a) % p == 0
                        for x, y in enumerate(rhs))
            mass[s] += 4 if roots == 4 else 1
    for s in set(mass) | set(row.traces) | {-row.elliptic_trace}:
        # An elliptic isomorphism class has (p-1)/|Aut| short models.
        expected = Fraction(mass[s], p - 1)
        if s == -row.elliptic_trace:
            expected += (int(p % 12 == 1) - Fraction(1, 3)) / 2
        require(row.traces[s] == expected, f"p={p}, s={s}: elliptic mass")


def check_examples(rows):
    p = 37
    row = rows[p]
    # Independently enumerate y for all x at each of the five smooth scales.
    expected_points = {10: 40, 26: 40, 11: 40, 27: 40, 36: 28}
    require({pow(r, 6, p) for r in range(1, p)} - {1} == expected_points.keys(),
            "p=37: complete list of smooth sixth-power scales")
    require(row.bases == (2, 4) and row.elliptic_trace == -10, "p=37: bases and elliptic trace")
    for base in row.bases:
        points = {
            c: 2 + sum((y * y - (base + x**3) * (base + c * x**3)) % p == 0
                       for x in range(p) for y in range(p))
            for c in expected_points
        }
        require(points == expected_points, f"p=37, b={base}: affine counts plus infinity")
        representatives = [c for c in points if c <= pow(c, -1, p)]
        traces = Counter(p + 1 - points[c] for c in representatives)
        parameter_mean = Fraction(sum(p + 1 - n for n in points.values()), len(points))
        require(traces == row.traces == {-2: 2, 10: 1}, "p=37: class trace multiset")
        require(row.mean == 2 and parameter_mean == Fraction(2, 5), "p=37: two means")

    row = rows[31]
    require(row.traces == {-8: 1, 4: 1} and row.mean == -2, "p=31: zero mean bias")
    for p in (31, 37):
        row = rows[p]
        squares = {x * x % p for x in range(1, p)}
        scales = {pow(x, 6, p) for x in range(1, p)} - {1}
        for base in row.bases:
            probabilities = []
            for c in sorted(scales):
                if c <= pow(c, -1, p):
                    # Check mixed fibers directly at abscissae, including all
                    # three abscissae over each nonzero cube.
                    mixed = sum(((base + x**3) % p in squares) !=
                                ((base + c * x**3) % p in squares) for x in range(1, p))
                    probabilities.append(Fraction(mixed, p - 1))
            average = sum(probabilities) / row.classes
            require(2 * (p - 1) * (average - Fraction(1, 2)) == row.mean + 2,
                    f"p={p}, b={base}: direct mean mixed-pair bias")


def write_csv(rows, path):
    with path.open("w", newline="", encoding="utf-8") as file:
        writer = csv.writer(file, lineterminator="\n")
        writer.writerow(("prime", "base", "base_squared", "elliptic_trace",
                         "genus_two_trace", "class_multiplicity", "geometric_classes",
                         "trace_sum", "mean_numerator", "mean_denominator"))
        for row in rows:
            mean = row.mean
            for trace, multiplicity in sorted(row.traces.items()):
                writer.writerow((row.prime, *row.bases, row.elliptic_trace, trace, multiplicity,
                                 row.classes, row.trace_sum, mean.numerator, mean.denominator))


def histogram_masses(samples, edges):
    masses = [Fraction(0) for _ in edges[:-1]]
    for value, weight in samples:
        require(edges[0] <= value <= edges[-1], f"sample outside histogram: {value}")
        # Half-open bins, with the right endpoint included in the final bin.
        index = min(bisect_right(edges, value) - 1, len(masses) - 1)
        masses[index] += weight
    require(sum(masses) == 1, "histogram must have total mass one")
    return masses


def distribution_histograms(rows):
    prime_count = len(rows)
    class_edges = [Fraction(i, 5) for i in range(-10, 11)]
    mean_limit = max(11, ceil(5 * max(abs(row.mean) for row in rows)))
    mean_edges = [Fraction(i, 5) for i in range(-mean_limit, mean_limit + 1)]
    # Every prime gets equal mass. Within a prime every geometric class gets
    # equal mass, so a trace gets its class multiplicity divided by class count.
    classes = ((trace / sqrt(row.prime), Fraction(multiplicity, prime_count * row.classes))
               for row in rows for trace, multiplicity in row.traces.items())
    means = ((row.mean, Fraction(1, prime_count)) for row in rows)
    return (class_edges, histogram_masses(classes, class_edges),
            mean_edges, histogram_masses(means, mean_edges))


def write_plot(histograms, path):
    import matplotlib

    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    from matplotlib.ticker import MaxNLocator

    class_edges, class_masses, mean_edges, mean_masses = histograms
    with plt.rc_context({"font.size": 8.5, "mathtext.fontset": "stix",
                         "axes.spines.top": False, "axes.spines.right": False,
                         "axes.linewidth": .5, "pdf.fonttype": 42}):
        fig, (classes, means) = plt.subplots(1, 2, figsize=(6.2, 2.45))
        fig.subplots_adjust(left=.081, right=.987, bottom=.22, top=.865, wspace=.28)
        for ax, title, xlabel, edges, masses, color in (
            (classes, "Trace across classes", r"Normalized trace $s/\sqrt{p}$",
             class_edges, class_masses, "#82aab9"),
            (means, "Mean across primes", r"Unscaled class mean $\overline{s}_p$",
             mean_edges, mean_masses, "#c89b83"),
        ):
            ax.bar([float(x) for x in edges[:-1]], [float(5 * m) for m in masses],
                   width=.2, align="edge", color=color, edgecolor="white", linewidth=.45)
            ax.set_title(title, loc="left", fontsize=9.5, weight="semibold", pad=7)
            ax.set_xlabel(xlabel)
            ax.set_ylabel("Density")
            ax.set_xticks(range(-2, 3))
            ax.set_xlim(float(edges[0]) - .025, float(edges[-1]) + .025)
            ax.yaxis.set_major_locator(MaxNLocator(nbins=4))
            ax.tick_params(width=.5, length=3)

        x = [i / 100 for i in range(-200, 201)]
        classes.plot(x, [sqrt(4 - t * t) / (2 * pi) for t in x], color="#153d50", lw=1.35)
        # Plot arcsine bin averages to represent its integrable endpoint singularities.
        cdf = [asin(max(-1., min(1., float(edge) / 2))) / pi for edge in mean_edges]
        arcsine_density = [5 * (right - left) for left, right in zip(cdf, cdf[1:])]
        means.stairs(arcsine_density, [float(edge) for edge in mean_edges],
                     baseline=None, color="#63391f", lw=1.35)
        for ax in (classes, means):
            ax.set_ylim(bottom=0)
        path.parent.mkdir(parents=True, exist_ok=True)
        fig.savefig(path, metadata={"CreationDate": None, "ModDate": None})
        plt.close(fig)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--plot", action="store_true", help="regenerate the PDF figure")
    parser.add_argument("--output-dir", type=Path, default=Path(__file__).resolve().parent)
    args = parser.parse_args()

    rows = [count_traces(p) for p in split_primes()]
    for row in rows:
        check_class_numbers(row)
        if row.prime <= 127:
            check_elliptic_weights(row)
    check_examples({row.prime: row for row in rows})
    plotted = [row for row in rows if row.prime > PLOT_LOWER_BOUND]
    histograms = distribution_histograms(plotted)
    args.output_dir.mkdir(parents=True, exist_ok=True)
    write_csv(rows, args.output_dir / "trace_statistics.csv")
    if args.plot:
        write_plot(histograms, args.output_dir / "figures" / "trace_distributions.pdf")

    print(f"Checked {len(rows):,} split primes and {sum(r.classes for r in rows):,} "
          "geometric classes on both noncube bases.")
    print(f"Hurwitz multiplicities and first moments agree. "
          f"Exactly {sum(row.mean == -2 for row in rows)} primes have zero mean bias.")
    print("Elliptic subgroup weights agree through p=127.")
    print("p=37: class traces -2, -2, 10; class mean 2; scale mean 2/5.")
    print("p=31: class traces -8, 4; class mean -2; zero mean mixed-pair bias.")
    print(f"Histogram sample: {len(plotted):,} primes and "
          f"{sum(r.classes for r in plotted):,} classes; each histogram has total mass 1.")
    print(f"Class means in the histogram sample range from {min(r.mean for r in plotted)} "
          f"to {max(r.mean for r in plotted)}.")


if __name__ == "__main__":
    main()
