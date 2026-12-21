#!/usr/bin/env python3
"""Plot rational cup ranks and integral cuspidal Smith factors for Paper 04."""
from __future__ import annotations

import json
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle

PYTHON = Path(__file__).resolve().parents[1]
AUDIT = PYTHON / "results" / "bianchi_sczech_cup_products_audit.json"
FIGURES = (
    PYTHON.parent / "preprints" / "automorphic-cohomology"
    / "04-bianchi-sczech-cup-products-cuspidal" / "figures"
)
NAME = "fig6_bianchi_sczech_cup_products"

RINGS = (
    ("zi_manifolds", r"$\mathbb{Z}[i]$"),
    ("zw_manifolds", r"$\mathbb{Z}[\omega]$"),
    ("o7_manifolds", r"$\mathcal{O}_{-7}$"),
)
LEVELS = {
    "6+omega": r"6+\omega",
    "1-2*tau_7": r"1-2\tau_7",
    "1+2*tau_7": r"1+2\tau_7",
    "3-2*tau_7": r"3-2\tau_7",
}

INK, TEAL, RUST = "#172326", "#006B69", "#A44221"
GRAY, LIGHT, RULE = "#505D60", "#D1DADD", "#95A5A9"


def _invariants(record: dict) -> list[int]:
    """Use the ordinary cups after saturating the degree-one characters."""
    factors = record["lattices"]["saturated_characters"]["cuspidal"]
    rank, dim = record["cusp_hit"], record["b1_cusp"]
    if len(factors) != rank or not 0 <= rank <= dim:
        raise ValueError(f"Inconsistent cuspidal rank at {record['level_label']}")
    if any(d < 1 for d in factors) or any(b % a for a, b in zip(factors, factors[1:])):
        raise ValueError(f"Invalid Smith factors at {record['level_label']}")
    return [d for d in factors if d != 1]


@plt.rc_context({
    "font.family": "DejaVu Serif", "font.size": 9, "mathtext.fontset": "stix",
    "pdf.fonttype": 42, "text.color": INK,
})
def make_fig6_bianchi_cup_products(audit: Path = AUDIT, output: Path = FIGURES) -> None:
    data = json.loads(audit.read_text(encoding="utf-8"))
    rows = [r for key, _ in RINGS for r in data[key]]
    if len(rows) != 11:
        raise ValueError("Figure 6 requires all eleven levels")

    # Work in typographic points so the figure remains legible at five inches.
    width, header, row, footer = 360, 20, 17, 22
    height = header + row * len(rows) + footer
    left, span, slash, factors_x = 87, 118, 237, 273
    unit = span / max(r["b1_cusp"] for r in rows)
    fig = plt.figure(figsize=(width / 72, height / 72))
    ax = fig.add_axes((0, 0, 1, 1), xlim=(0, width), ylim=(height, 0))
    ax.set_axis_off()

    def label(x, y, text, *, size=9, align="left", color=INK, bold=False):
        ax.text(x, y, text, va="center", ha=align, color=color, fontsize=size,
                weight="bold" if bold else "normal")

    def block(x, y, w, color):
        ax.add_patch(Rectangle((x, y - 3.75), w, 7.5, facecolor=color, edgecolor="none"))

    def parity_tick(x, y):
        ax.plot([x, x], [y - 5, y + 5], color=RUST, lw=1.35, solid_capstyle="butt")

    for x, text in ((17, "Ring"), (58, "Level"), (left + span / 2, "Cuspidal dimension"),
                    (slash, "Rank / dim.")):
        label(x, 10, text, size=8.3, align="center", bold=True)
    label(factors_x, 10, "Smith factors > 1", size=8.3, bold=True)
    ax.hlines([1, header, height - footer], 1, width - 1, color=INK, lw=0.65)

    top = header
    for key, ring in RINGS:
        records = data[key]
        if top != header:
            ax.hlines(top, 1, width - 1, color=RULE, lw=0.55)
        label(17, top + row * len(records) / 2, ring, size=11.5, align="center")
        for r in records:
            y = top + row / 2
            level = r["level_label"]
            label(58, y, f"${LEVELS.get(level, level)}$", size=10.4, align="center")
            rank, dim = r["cusp_hit"], r["b1_cusp"]
            factors = _invariants(r)
            for k in range(dim):
                block(left + k * unit, y, unit - 0.6, TEAL if k < rank else LIGHT)
            if key == "zi_manifolds":
                even = r["h1_cusp_L_plus"]
                if not rank <= even <= dim:
                    raise ValueError(f"Invalid parity bound at {level}")
                parity_tick(left + unit * even - 0.3, y)
            label(slash - 4, y, str(rank), align="right", color=TEAL, bold=True)
            label(slash, y, "/", color=GRAY, align="center")
            label(slash + 4, y, str(dim))
            if factors:
                label(factors_x, y, ", ".join(map(str, factors)), color=RUST, size=8.7)
            else:
                label(factors_x, y, "none" if rank else "rank zero", color=GRAY, size=8)
            top += row

    y = top + footer / 2
    block(5, y, 10, TEAL)
    label(19, y, "Cup rank", size=8.2)
    block(78, y, 10, LIGHT)
    label(92, y, "Remaining dimension", size=8.2)
    parity_tick(228, y)
    label(235, y, r"Gaussian $L^*=+1$ bound", size=8.2)

    output.mkdir(parents=True, exist_ok=True)
    fig.savefig(output / f"{NAME}.pdf", metadata={"CreationDate": None, "ModDate": None})
    fig.savefig(output / f"{NAME}.png", dpi=300)
    plt.close(fig)
    print(f"Wrote {NAME}.pdf and {NAME}.png in {output}")


if __name__ == "__main__":
    make_fig6_bianchi_cup_products()
