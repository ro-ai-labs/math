"""Plot the reduction of ordinary cups of saturated characters for Paper 05."""
from __future__ import annotations

import json
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle

ROOT = Path(__file__).resolve().parents[1]
AUDIT_PATH = ROOT / "results" / "bianchi_torsion_and_lvalues_audit.json"
FIG_DIR = ROOT.parent / "preprints" / "automorphic-cohomology" / "05-bianchi-sczech-torsion-and-bsd" / "figures"
NAME = "fig7_bianchi_torsion_and_bsd"

# Each group compares reductions of one and the same integral cup image.
GROUPS = (
    ("zi", (5, 2), r"$5+2i$", (3, 5)),
    ("zi", (6, 1), r"$6+i$", (3, 5)),
    ("o7", (1, 2), r"$1+2\tau$", (2, 3, 5)),
    ("o7", (3, 2), r"$3+2\tau$", (2,)),
    ("zw", (5, 2), r"$5+2\omega$", (3, 5)),
)
RINGS = {"zi": r"$\mathbb{Z}[i]$", "o7": r"$\mathcal{O}_{-7}$", "zw": r"$\mathbb{Z}[\omega]$"}
INK, TEAL, RUST = "#172326", "#006B69", "#A44221"
FREE, RULE, GRAY = "#B8CBD0", "#95A5A9", "#505D60"


def _layers(record: dict, q: int):
    reduction = record["moduli"][str(q)]
    layers = reduction["layers"]["saturated_characters"]
    free = layers["free_rank"]
    pure = layers["torsion_from_integral_torsion"]
    extra = layers["torsion_from_divisible_free_part"]
    hidden = layers["invisible_torsion"]
    total = layers["total_rank"]
    factors = record["integral"]["saturated_characters"]["torsion_in_image"]
    if min(free, pure, extra, hidden) < 0 or free + pure + extra != total:
        raise ValueError(f"Inconsistent cup dimensions at {record['level']} mod {q}")
    if pure + hidden != sum(a % q == 0 for a in factors) or total > reduction["dim_H2_Fq"]:
        raise ValueError(f"Inconsistent torsion dimensions at {record['level']} mod {q}")
    return free, pure, extra, total, hidden


@plt.rc_context({
    "font.family": "DejaVu Serif", "font.size": 9, "mathtext.fontset": "stix",
    "pdf.fonttype": 42, "text.color": INK,
})
def make_fig7(audit: Path = AUDIT_PATH, output: Path = FIG_DIR) -> None:
    data = json.loads(audit.read_text(encoding="utf-8"))
    census = {(r["ring"], tuple(r["level"])): r for r in data["torsion_cohomology_census"]}
    rows = sum(len(qs) for _, _, _, qs in GROUPS)
    maximum = max(max(census[k, lvl]["Q_total_cup_rank"], _layers(census[k, lvl], q)[3])
                  for k, lvl, _, qs in GROUPS for q in qs)

    width, header, row, footer = 5.3 * 72, 21, 17.5, 23
    height = header + row * rows + footer
    left, span, total_x, hidden_x = 108, 173, 303, 351
    unit = span / maximum
    fig = plt.figure(figsize=(width / 72, height / 72))
    ax = fig.add_axes((0, 0, 1, 1), xlim=(0, width), ylim=(height, 0))
    ax.set_axis_off()

    def label(x, y, text, *, size=9, align="center", color=INK, bold=False):
        ax.text(x, y, text, va="center", ha=align, color=color, fontsize=size,
                weight="bold" if bold else "normal")

    def block(x, y, w, color):
        ax.add_patch(Rectangle((x, y - 4.1), w, 8.2, facecolor=color, edgecolor="none"))

    def reference(x, y):
        ax.plot([x, x], [y - 6, y + 6], color=INK, linewidth=1.05, solid_capstyle="butt")

    for x, text in ((17, "Ring"), (59, "Level"), (92, r"$q$"), (left + span / 2, "Cup image"),
                    (total_x, "Rank"), (hidden_x, "Invisible")):
        label(x, header / 2, text, size=10 if x == 92 else 8.5, bold=True)
    ax.hlines([1, header, height - footer], 1, width - 1, color=INK, lw=0.65)

    top = header
    for ring, level, title, primes in GROUPS:
        record = census[ring, level]
        if top != header:
            ax.hlines(top, 1, width - 1, color=RULE, lw=0.5)
        mid = top + row * len(primes) / 2
        label(17, mid, RINGS[ring], size=11.4)
        label(59, mid, title, size=10.4)
        for q in primes:
            y = top + row / 2
            label(92, y, str(q))
            free, pure, extra, total, hidden = _layers(record, q)
            for k, color in enumerate([FREE]*free + [TEAL]*pure + [RUST]*extra):
                block(left + k * unit, y, unit - 0.6, color)
            reference(left + record["Q_total_cup_rank"] * unit - 0.3, y)
            label(total_x, y, str(total), bold=True)
            label(hidden_x, y, str(hidden), bold=bool(hidden), color=INK if hidden else GRAY)
            top += row

    y = top + footer / 2
    for x, color, text in ((4, FREE, "Free projection"), (98, TEAL, "Integral torsion"),
                           (196, RUST, r"Image of $\kappa_q$")):
        block(x, y, 10, color)
        label(x + 14, y, text, align="left", size=8.3)
    reference(288, y)
    label(295, y, "Rational rank", align="left", size=8.3)

    output.mkdir(parents=True, exist_ok=True)
    fig.savefig(output / f"{NAME}.pdf", metadata={"CreationDate": None, "ModDate": None})
    fig.savefig(output / f"{NAME}.png", dpi=300)
    plt.close(fig)
    print(f"Wrote {NAME}.pdf and {NAME}.png in {output}")


if __name__ == "__main__":
    make_fig7()
