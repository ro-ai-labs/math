"""Figure 12. The two Frobenius eigenspaces and the eight odd genus lines."""
from __future__ import annotations

import json
import os
from collections import Counter
from itertools import groupby
from pathlib import Path

os.environ.setdefault("MPLCONFIGDIR", "/tmp/matplotlib_paper10")
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Patch, Rectangle

ROOT = Path(__file__).resolve().parents[2]
AUDIT = ROOT / "python" / "results" / "weight_deformed_gross_stark_audit.json"
OUT = (ROOT / "preprints" / "explicit-class-field-theory" /
       "10-weight-deformed-overconvergent-gross-stark" / "figures" /
       "fig12_weight_deformed_gross_stark.pdf")

INK, SEA, RUST = "#21354b", "#006e70", "#a53d26"
RATIO = dict(fc=INK, ec=INK, lw=.7)
NORM = dict(fc="#b5ddd9", ec=SEA, lw=.9)
GENUS = dict(fc="#fff3e7", ec=RUST, lw=.9, hatch="////")


def ranks(path: Path) -> list[tuple[int, int, int, int, int]]:
    """Return p, D and the dimensions of the projected, norm and genus parts."""
    report = json.loads(path.read_text(encoding="utf-8"))
    counts = Counter((r["p"], r["D"]) for r in report["act3_non_torsion_genus_units"])
    rows = []
    for row in report["act3_all_16_unprojected_entries"]:
        p, D = row["p"], row["D"]
        full, t = row["h_plus"] // 2, row["genus_units_count"]
        if t != counts[p, D] or full != row["odd_rank_h_plus_over_2"]:
            raise ArithmeticError(f"Inconsistent rank data at p={p}, D={D}")
        # Inverse pairs of nonquadratic characters contribute once to each
        # side. Each odd quadratic character contributes only to the norm.
        projected, rem = divmod(full - t, 2)
        expected = {"projected": projected, "norm": projected + t, "full": full}
        if rem or projected < 0 or row["ranks"] != expected:
            raise ArithmeticError(f"Unexpected character count at p={p}, D={D}")
        rows.append((p, D, projected, projected + t, t))
    totals = tuple(sum(r[i] for r in rows) for i in (2, 3, 4))
    if len({r[:2] for r in rows}) != len(rows) or len(rows) != 16 or totals != (20, 28, 8):
        raise ArithmeticError("Unexpected Frobenius rank totals")
    return sorted(rows)


def main() -> None:
    data = ranks(AUDIT)
    plt.rcParams.update({
        "font.family": "DejaVu Serif", "font.size": 9, "pdf.fonttype": 42,
        "mathtext.fontset": "dejavuserif", "text.color": INK, "hatch.linewidth": .8,
    })
    # Lay out the page in printer's points at the manuscript's column width.
    width, height = 446, 190
    fig = plt.figure(figsize=(width / 72, height / 72))
    ax = fig.add_axes((0, 0, 1, 1), xlim=(0, width), ylim=(0, height))
    ax.axis("off")

    def label(x, y, text, **kwargs):
        ax.text(x, y, text, va="center", ha=kwargs.pop("ha", "center"), **kwargs)

    def rule(x0, x1, y, color="#a6b5c2", lw=.65):
        ax.plot([x0, x1], [y, y], color=color, lw=lw, solid_capstyle="butt")

    tile, step = 15, 17
    baseline = 90

    def square(x, j, style):
        y = baseline + step * j
        ax.add_patch(Rectangle((x - tile/2, y - tile/2), tile, tile, **style))

    x = 60
    for p, members in groupby(data, key=lambda row: row[0]):
        start = x
        for _, D, projected, norm, _ in members:
            label(x, 161, str(D), fontsize=8.5)
            for i in range(projected):
                square(x, -i - .5, RATIO)
            for i in range(norm):
                square(x, i + .5, NORM if i < projected else GENUS)
            label(x, 36, str(projected + norm), fontsize=9.5)
            x += 21
        end = x - 21
        rule(start - 9, end + 9, 171, INK, .8)
        label((start + end)/2, 181, f"$p={p}$", fontsize=10)
        x += 9

    label(1, 161, "$D$", fontsize=10, ha="left")
    label(429, 161, "Total", fontsize=9)
    rule(0, width, 151)
    rule(0, width, baseline, INK, .7)
    rule(0, width, 48)
    projected = sum(row[2] for row in data)
    norm = sum(row[3] for row in data)
    for name, y, rank in [("Norm", 112, norm), ("Ratio", 71, projected),
                          ("Full", 36, projected + norm)]:
        label(1, y, name, ha="left", fontsize=9.5)
        label(429, y, str(rank), fontsize=10.5, fontweight="bold")
    rule(0, width, 24, INK, .8)

    marks = [Patch(**RATIO, label="Projected part"),
             Patch(**NORM, label="Norm from character pairs"),
             Patch(**GENUS, label="Odd genus characters")]
    fig.legend(handles=marks, loc="lower center", ncol=3, frameon=False,
               borderaxespad=0, borderpad=.4, handlelength=1.3,
               columnspacing=1.9, handletextpad=.6, fontsize=9)
    fig.savefig(OUT, metadata={"CreationDate": None, "ModDate": None})
    plt.close(fig)


if __name__ == "__main__":
    main()
