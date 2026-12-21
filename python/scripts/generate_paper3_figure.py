#!/usr/bin/env python3
"""Plot the Smith factors and paired link evaluations from the Paper 3 audit."""
from __future__ import annotations

import json
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Patch
from matplotlib.ticker import NullLocator

PKG_DIR = Path(__file__).resolve().parent.parent
AUDIT = PKG_DIR / "results" / "universal_sczech_and_two_bridge_audit.json"
FIG_DIR = (
    PKG_DIR.parent / "preprints" / "automorphic-cohomology"
    / "03-universal-bianchi-sczech-cocycles" / "figures"
)

INK = "#162C40"
GRID = "#CFD9DE"
BLUE = "#005F86"
ORANGE = "#AB4414"


def _plot_factors(ax, certificate: dict) -> None:
    """Each horizontal slice counts factors of a given value in the Smith form."""
    rows = [
        ("Raw", certificate["smith_factors"]),
        (r"Normalized by $1/\tau_7^2$", certificate["normalized_smith_factors"]),
    ]
    colors = {1: "#C9E4EE", 2: "#387B93", 4: "#193955"}
    rank = len(rows[0][1])
    for y, (label, factors) in zip((1, 0), rows):
        if len(factors) != rank or set(factors) - colors.keys():
            raise ValueError(f"Unexpected Smith factors for {label}")
        left = 0
        for factor, color in colors.items():
            n = factors.count(factor)
            if n:
                ax.barh(y, n, left=left, height=0.46, color=color, edgecolor="white")
                ax.text(left + n / 2, y, str(n), ha="center", va="center",
                        color=INK if factor == 1 else "white", weight="bold")
                left += n
        exponent = factors.count(2) + 2 * factors.count(4)
        ax.text(0, y + 0.30, label, va="bottom")
        ax.text(rank, y + 0.30, rf"Index $2^{{{exponent}}}$", ha="right", va="bottom")

    ax.legend(handles=[Patch(color=c, label=f"Factor {d}") for d, c in colors.items()],
              ncol=3, loc="lower center", bbox_to_anchor=(0.5, 1.03), handlelength=1.1)
    ax.set_xlim(0, rank)
    ax.set_ylim(-0.49, 1.64)
    ax.set_xticks(range(0, rank + 1, 3))
    ax.set_yticks([])
    ax.spines["left"].set_visible(False)
    ax.set_xlabel("Number of Smith factors")


def _plot_divisions(ax, samples: dict) -> None:
    """For each link and length, both algorithms evaluate the same input word."""
    links = [
        (r"$6_2^2$", samples["scaling_6_2_2"], BLUE, "o"),
        (r"$6_3^2$", samples["scaling_6_3_2"], ORANGE, "s"),
    ]
    lengths = [row["word_len"] for row in links[0][1]]
    for link, rows, color, marker in links:
        if [row["word_len"] for row in rows] != lengths:
            raise ValueError("The links must have matching word lengths")
        # A small filled marker remains visible inside an open one when two
        # division counts are very close at the same word length.
        ax.plot(lengths, [row["direct_divisions"] for row in rows], label=f"{link} direct",
                color=color, marker=marker, markersize=5, zorder=3)
        ax.plot(lengths, [row["total_divisions"] for row in rows], label=f"{link} power",
                color=color, marker=marker, markersize=8, linestyle="--", markerfacecolor="white")

    ax.set_xscale("log", base=2)
    ax.set_yscale("log")
    ax.set_xticks(lengths, labels=lengths)
    ax.yaxis.set_minor_locator(NullLocator())
    ax.grid(axis="y", color=GRID, linewidth=0.75)
    ax.set_xlabel("Input word length")
    ax.set_ylabel("Total ring divisions")
    ax.legend(ncol=4, loc="lower center", bbox_to_anchor=(0.5, 1.03), handlelength=1.75)


def make_fig5_universal_two_bridge_links() -> None:
    audit = json.loads(AUDIT.read_text(encoding="utf-8"))
    plt.rcParams.update({
        "font.family": "DejaVu Serif", "mathtext.fontset": "dejavuserif",
        "font.size": 12, "text.color": INK, "axes.labelcolor": INK,
        "axes.labelpad": 6, "axes.edgecolor": "#78909C", "axes.axisbelow": True,
        "axes.spines.right": False, "axes.spines.top": False,
        "xtick.color": INK, "ytick.color": INK, "xtick.labelsize": 11, "ytick.labelsize": 11,
        "lines.linewidth": 1.8, "lines.markeredgewidth": 1.25,
        "legend.frameon": False, "legend.fontsize": 10.5, "legend.borderaxespad": 0,
        "legend.handletextpad": 0.45, "legend.columnspacing": 1.15,
        "pdf.fonttype": 42,
    })
    fig, (left, right) = plt.subplots(1, 2, figsize=(10.8, 4.1),
                                      gridspec_kw={"width_ratios": [0.83, 1]})
    fig.subplots_adjust(left=0.035, right=0.98, bottom=0.18, top=0.75, wspace=0.32)
    _plot_factors(left, audit["o7_cusp_and_h1_certificate"])
    _plot_divisions(right, audit["two_bridge_links_verification"])
    left.set_title(r"(a) Smith factors at level $2\tau_7$", y=1.23, weight="bold", fontsize=13)
    right.set_title("(b) Evaluating both linking numbers", y=1.23, weight="bold", fontsize=13)

    FIG_DIR.mkdir(parents=True, exist_ok=True)
    path = FIG_DIR / "fig5_universal_two_bridge_links"
    fig.savefig(path.with_suffix(".pdf"), bbox_inches="tight",
                metadata={"CreationDate": None, "ModDate": None})
    fig.savefig(path.with_suffix(".png"), bbox_inches="tight", dpi=220)
    plt.close(fig)
    print(f"Saved {path}.pdf and {path}.png")


if __name__ == "__main__":
    make_fig5_universal_two_bridge_links()
