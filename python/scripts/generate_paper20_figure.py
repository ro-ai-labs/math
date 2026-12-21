#!/usr/bin/env python3
"""Illustrate the disk law in Paper 20. This plot is independent of the proof.

The left panel integrates the angular intervals analytically. The right
panel uses exact integer counts. Only rendering and displaying the limiting
curves require floating-point arithmetic.
"""

import math
import sys
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt

PAPER = (
    Path(__file__).resolve().parents[2]
    / "preprints"
    / "explicit-class-field-theory"
    / "20-sharp-gaussian-extremality-maximizer-classification"
)
sys.path.insert(0, str(PAPER))
from verify_edge import above_endpoint, primary_population
from verify_profiles import BREAKS, LINES, verify_profiles

HALF = math.pi / 2


def pieces(lines, breaks):
    angles = [0, *(math.atan(t) for t in breaks), HALF]
    return [
        (angles[j], angles[j + 1], math.hypot(a, b), math.atan2(b, a))
        for j, (a, b) in enumerate(lines)
    ]


def cdf(curve, z):
    # On a segment f(theta) = amplitude * cos(theta - center).
    excess = 0
    for start, end, amplitude, center in curve:
        if z < amplitude:
            delta = math.acos(z / amplitude)
            excess += max(0, min(end, center + delta) - max(start, center - delta))
    return max(0, 1 - excess / HALF)


def draw():
    weights = verify_profiles()
    p = pieces([(4 / 20, 2 / 20), (0, 1 / 4)], [4 / 3])
    q = pieces([(4 / 20, -2 / 20), (3 / 20, 1 / 20), (0, 1 / 4)], [1 / 3, 3 / 4])
    both = [(float(w), pieces([LINES[k] for k in key], BREAKS[key])) for key, w in weights.items()]
    grid = [(800 + i) / 10000 for i in range(1701)]
    common = [cdf(p, z) for z in grid]
    single = [cdf(q, z) for z in grid]
    double = [sum(w * cdf(curve, z) for w, curve in both) for z in grid]
    combined = [(20 * x + 4 * y + d) / 25 for x, y, d in zip(common, single, double, strict=True)]
    for z, v in zip(grid, combined, strict=True):
        if z >= 1 / (2 * math.sqrt(5)) and abs(v - 2 * math.asin(4 * z) / math.pi) > 1e-10:
            raise ValueError(f"Incorrect upper branch at {z}")

    plt.rcParams.update(
        {
            "font.family": "serif",
            "font.size": 9.2,
            "mathtext.fontset": "cm",
            "pdf.fonttype": 42,
            "axes.spines.top": False,
            "axes.spines.right": False,
            "axes.linewidth": 0.65,
            "axes.edgecolor": "#546470",
            "xtick.color": "#243846",
            "ytick.color": "#243846",
            "text.color": "#162d40",
        }
    )
    fig, (left, right) = plt.subplots(1, 2, figsize=(8.0, 2.95))
    fig.subplots_adjust(left=0.066, bottom=0.21, top=0.858, right=0.985, wspace=0.25)
    for ax in (left, right):
        ax.grid(axis="y", color="#dce4e8", linewidth=0.55)
        ax.tick_params(length=3, pad=3, labelsize=8.6)
        ax.set_axisbelow(True)
    left.set_title(r"(a)  Limiting probability   $F(z)$", loc="left", fontsize=10, pad=8)
    left.set_xlim(0.08, 0.25)
    left.set_ylim(0, 1.01)
    left.set_xticks([0.08, 0.12, 0.16, 0.20, 0.25])
    left.set_xlabel(r"Threshold $z$", labelpad=3)
    left.plot(grid, common, color="#627aa0", linestyle="--", lw=1.1, label=r"$P$")
    left.plot(grid, single, color="#ab4b1b", linestyle="-.", lw=1.25, label=r"$Q$")
    left.plot(grid, double, color="#087970", linestyle=":", lw=1.7, label=r"$5\mid c$")
    left.plot(grid, combined, color="#172e4b", lw=1.55, label="All primary")
    left.legend(loc="upper left", frameon=False, fontsize=8.2, handlelength=2.2, borderaxespad=0.35)

    radii = list(range(24, 181)) + [round(181 * 1.013**j) for j in range(323)]
    values = [math.sqrt(r) * above_endpoint(r) / primary_population(r) for r in radii]
    right.set_title(
        r"(b)  Scaled exceedance   $\sqrt{R}\,\Pr_R(Z>1/4)$", loc="left", fontsize=10, pad=8
    )
    right.set_xscale("log")
    right.set_xlim(24, 12000)
    right.set_xticks(
        [30, 100, 300, 1000, 3000, 10000], ["30", "100", "300", "1000", "3000", "10000"]
    )
    right.minorticks_off()
    right.set_xlabel(r"Disk radius $R$", labelpad=3)
    right.plot(radii, values, color="#087970", lw=1.1)
    right.axhline(8 / (3 * math.pi), ls="--", lw=1.1, color="#ab4b1b")
    right.text(2700, 0.935, r"$8/(3\pi)$", ha="center", color="#994515", fontsize=10)
    right.set_ylim(0.75, 1.51)
    right.set_yticks([0.8, 1, 1.2, 1.4])
    destination = PAPER / "figures" / "disk_law.pdf"
    destination.parent.mkdir(exist_ok=True)
    fig.savefig(
        destination,
        metadata={
            "CreationDate": None,
            "ModDate": None,
            "Title": "The disk law for Gaussian reciprocity maxima",
        },
    )
    plt.close(fig)


if __name__ == "__main__":
    draw()
