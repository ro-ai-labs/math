"""Paper 07. Exact Gaussian disk covering and rational winding dimensions."""
from __future__ import annotations

from fractions import Fraction
import json
import math
import os
from pathlib import Path
import re
import sys

os.environ.setdefault("MPLCONFIGDIR", "/tmp/matplotlib_paper7")

import matplotlib
matplotlib.use("Agg")
import matplotlib.patches as patches
import matplotlib.pyplot as plt

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "python" / "src"))

from ecdlp_barriers.modular_tower import OCTANT_VORONOI_DISKS


def _d4_orbit(cx: float, cy: float) -> list[tuple[float, float]]:
    pts = set()
    for sx in (1.0, -1.0):
        for sy in (1.0, -1.0):
            pts.add((round(sx * cx, 10), round(sy * cy, 10)))
            pts.add((round(sx * cy, 10), round(sy * cx, 10)))
    return sorted(pts)


def _clip_polygon_halfplane(
    poly: list[tuple[Fraction, Fraction]],
    a: Fraction,
    b: Fraction,
    c: Fraction,
) -> list[tuple[Fraction, Fraction]]:
    """Exact rational Sutherland-Hodgman clip to a*x + b*y <= c."""
    if not poly:
        return []
    out: list[tuple[Fraction, Fraction]] = []
    n = len(poly)
    for i in range(n):
        p1 = poly[i]
        p2 = poly[(i + 1) % n]
        v1 = a * p1[0] + b * p1[1] - c
        v2 = a * p2[0] + b * p2[1] - c
        in1 = v1 <= 0
        in2 = v2 <= 0
        if in1 and in2:
            out.append(p2)
        elif in1 and not in2:
            t = v1 / (v1 - v2)
            out.append((p1[0] + t * (p2[0] - p1[0]), p1[1] + t * (p2[1] - p1[1])))
        elif not in1 and in2:
            t = v1 / (v1 - v2)
            out.append((p1[0] + t * (p2[0] - p1[0]), p1[1] + t * (p2[1] - p1[1])))
            out.append(p2)
    # Deduplicate consecutive identical vertices
    cleaned: list[tuple[Fraction, Fraction]] = []
    for pt in out:
        if not cleaned or cleaned[-1] != pt:
            cleaned.append(pt)
    if len(cleaned) > 1 and cleaned[0] == cleaned[-1]:
        cleaned.pop()
    return cleaned


def _poly_area(poly: list[tuple[Fraction, Fraction]]) -> Fraction:
    if len(poly) < 3:
        return Fraction(0, 1)
    s = Fraction(0, 1)
    n = len(poly)
    for i in range(n):
        x1, y1 = poly[i]
        x2, y2 = poly[(i + 1) % n]
        s += x1 * y2 - x2 * y1
    return abs(s) / 2


def _extract_disjoint_bsp_cells_from_lean() -> list[tuple[str, list[tuple[Fraction, Fraction]]]]:
    """Parse the exact 29 half-plane splits from Paper7/GaussianVoronoi.lean into 30 disjoint polygons."""
    lean_path = (
        ROOT
        / "preprints"
        / "explicit-class-field-theory"
        / "07-modular-curve-reciprocity-tower"
        / "lean"
        / "Paper7"
        / "GaussianVoronoi.lean"
    )
    lines = lean_path.read_text(encoding="utf-8").splitlines()
    thm_start = next(i for i, ln in enumerate(lines) if ln.startswith("theorem octant_covered"))
    start = next(i for i in range(thm_start, len(lines)) if ":= by" in lines[i])
    end = next(i for i in range(start + 1, len(lines)) if ln_starts_next(lines[i]))
    body = [ln for ln in lines[start + 1 : end] if ln.strip()]

    split_re = re.compile(r"by_cases\s+h\d+\s*:\s*(x \+ y|x - y|x|y)\s*≤\s*\((\d+)(?:\s*/\s*(\d+))?\s*:\s*ℚ\)")
    leaf_re = re.compile(r"exact\s*⟨\.([A-Za-z0-9_]+),")

    def parse_node(idx: int, poly: list[tuple[Fraction, Fraction]]) -> tuple[int, list[tuple[str, list[tuple[Fraction, Fraction]]]]]:
        ln = body[idx].strip()
        m_leaf = leaf_re.search(ln)
        if m_leaf:
            return idx + 1, [(m_leaf.group(1), poly)]
        m_split = split_re.search(ln)
        assert m_split, f"Unexpected line in octant_covered: {ln}"
        expr, num_s, den_s = m_split.group(1), m_split.group(2), m_split.group(3)
        rhs = Fraction(int(num_s), int(den_s) if den_s else 1)
        if expr == "x":
            a, b = Fraction(1), Fraction(0)
        elif expr == "y":
            a, b = Fraction(0), Fraction(1)
        elif expr == "x + y":
            a, b = Fraction(1), Fraction(1)
        else:
            a, b = Fraction(1), Fraction(-1)
        # Next line is '·' for true branch (a*x + b*y <= rhs)
        assert body[idx + 1].strip() == "·"
        poly_l = _clip_polygon_halfplane(poly, a, b, rhs)
        next_idx, cells_l = parse_node(idx + 2, poly_l)
        # Next line is '·' for false branch (-a*x - b*y <= -rhs)
        assert body[next_idx].strip() == "·"
        poly_r = _clip_polygon_halfplane(poly, -a, -b, -rhs)
        end_idx, cells_r = parse_node(next_idx + 1, poly_r)
        return end_idx, cells_l + cells_r

    octant_tri = [(Fraction(0), Fraction(0)), (Fraction(2), Fraction(0)), (Fraction(1), Fraction(1))]
    _, cells = parse_node(0, octant_tri)
    assert len(cells) == 30, f"Expected 30 BSP cells, got {len(cells)}"
    tot_area = sum((_poly_area(p) for _, p in cells), Fraction(0, 1))
    assert tot_area == Fraction(1, 1), f"BSP cells area sum = {tot_area} != 1"
    for dname, poly in cells:
        cx, cy, r2 = OCTANT_VORONOI_DISKS[dname]
        for vx, vy in poly:
            assert (vx - cx) ** 2 + (vy - cy) ** 2 <= r2, f"Cell {dname} vertex ({vx},{vy}) outside disk"
    return cells


def ln_starts_next(line: str) -> bool:
    return line.startswith("/--") or line.startswith("theorem voronoi_covered_4quad")


def main() -> None:
    audit_path = ROOT / "python" / "results" / "modular_curve_reciprocity_tower_audit.json"
    data = json.loads(audit_path.read_text(encoding="utf-8"))
    bsp_cells = _extract_disjoint_bsp_cells_from_lean()

    plt.rcParams.update({"font.family": "serif", "font.size": 9.2})
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.0, 4.4), dpi=300)

    # --- Left Panel (a): 45-Disk Voronoi Diamond & Exact Disjoint 30-Cell Octant BSP ---
    diamond = patches.Polygon(
        [(2, 0), (0, 2), (-2, 0), (0, -2)],
        closed=True, facecolor="#f8f9f9", edgecolor="#1c2833", linewidth=1.6, zorder=1,
    )
    ax1.add_patch(diamond)

    disk_styles = {
        "D1":    ("#266981", 0.16, "#1b4f72", 1.1),
        "D_odd": ("#266981", 0.15, "#1b4f72", 0.9),
        "D5":    ("#266981", 0.14, "#1b4f72", 0.85),
        "D9ax":  ("#266981", 0.14, "#1b4f72", 0.85),
        "D8_0":  ("#266981", 0.14, "#1b4f72", 0.85),
        "D9dg":  ("#d68910", 0.22, "#9a7d0a", 1.0),
        "D8_1":  ("#d68910", 0.22, "#9a7d0a", 1.0),
        "De_d":  ("#c0392b", 0.24, "#922b21", 1.0),
        "De_a":  ("#c0392b", 0.24, "#922b21", 1.0),
    }

    for name, (cx_f, cy_f, r2_f) in OCTANT_VORONOI_DISKS.items():
        fc, alpha, ec, lw = disk_styles[name]
        rad = math.sqrt(float(r2_f))
        for (px, py) in _d4_orbit(float(cx_f), float(cy_f)):
            circ = patches.Circle(
                (px, py), rad, facecolor=fc, alpha=alpha, edgecolor=ec,
                linewidth=lw, zorder=2,
            )
            circ.set_clip_path(diamond)
            ax1.add_patch(circ)

    # Draw the 30 cells parsed from the octant proof in Lean.
    for (_dname, poly_q) in bsp_cells:
        verts = [(float(vx), float(vy)) for vx, vy in poly_q]
        poly = patches.Polygon(
            verts, closed=True, facecolor="none", edgecolor="#2c3e50",
            linewidth=0.6, alpha=0.88, zorder=4,
        )
        ax1.add_patch(poly)

    octant = patches.Polygon(
        [(0, 0), (2, 0), (1, 1)], closed=True,
        facecolor="none", edgecolor="#000000", linewidth=1.7, linestyle="--", zorder=5,
    )
    ax1.add_patch(octant)
    ax1.text(0.62, 0.24, r"$T$", fontsize=11, fontweight="bold", color="#000000", zorder=6)

    ax1.set_xlim(-2.15, 2.15)
    ax1.set_ylim(-2.15, 2.15)
    ax1.set_aspect("equal", "box")
    ax1.set_title("Gaussian reduction", fontsize=12, pad=10)
    ax1.set_xlabel(r"$\mathrm{Re}(A/c)$")
    ax1.set_ylabel(r"$\mathrm{Im}(A/c)$")
    ax1.set_xticks(range(-2, 3))
    ax1.set_yticks(range(-2, 3))
    ax1.grid(True, linestyle=":", alpha=0.25)
    ax1.legend(handles=[patches.Patch(facecolor=color, label=label, alpha=.68)
                        for color, label in [("#266981", "No error"), ("#d68910", "Unit error"),
                                             ("#c0392b", "Even cusp")]],
               loc="upper center", bbox_to_anchor=(.5, -.18), fontsize=8.5,
               handlelength=1, ncol=3, frameon=False, columnspacing=1)

    winding = data["winding_ranks"]
    levels = [7, 11, 13, 29, 37, 59]
    # g(X_0(2p)) for odd primes >3. The only possible elliptic points have order two.
    genera = [(p+1)//4-1 for p in levels]
    old = [winding[str(p)]["winding_ranks"][0] for p in levels]
    selected = [winding[str(p)]["parabolic_rank"] for p in levels]
    total = [winding[str(p)]["winding_ranks"][1] for p in levels]
    assert [a+b for a, b in zip(old, selected)] == total
    missing = [g-h for g, h in zip(genera, total)]
    assert min(missing) >= 0
    ax2.set_title("Central values and the orbit sum", fontsize=12, pad=10)
    ax2.set_axisbelow(True)
    ax2.grid(True, axis="y", color="#dde2e4", linewidth=.7)
    for values, base, color, label in [
        (selected, [0]*len(levels), "#155f70", "Selected"),
        (old, selected, "#a9c8d1", "Other old line"),
        (missing, total, "#c56a30", r"$L(f,1)=0$"),
    ]:
        ax2.bar(range(len(levels)), values, bottom=base, color=color, width=.68, label=label)
        for x, (v, b) in enumerate(zip(values, base)):
            if v:
                ax2.text(x, b+v/2, str(v), color="#142f3b" if color == "#a9c8d1" else "white",
                         ha="center", va="center", fontsize=9, fontweight="bold")
    ax2.set_xticks(range(len(levels)), [str(p) for p in levels])
    ax2.set_xlabel(r"Prime $p$")
    ax2.set_ylim(0, 14.6)
    ax2.set_ylabel(r"Dimension in $S_2(\Gamma_0(2p))$")
    ax2.legend(loc="upper center", bbox_to_anchor=(.5, -.18), ncol=3,
               columnspacing=1, fontsize=8.5, frameon=False, handlelength=1)
    for ax in (ax1, ax2):
        ax.spines["right"].set_visible(False)
        ax.spines["top"].set_visible(False)
        ax.tick_params(length=2.5, color="#6e8694")
    fig.subplots_adjust(left=.06, bottom=.22, right=.985, top=.88, wspace=.28)
    directory = (ROOT / "preprints" / "explicit-class-field-theory" /
                 "07-modular-curve-reciprocity-tower" / "figures")
    directory.mkdir(parents=True, exist_ok=True)
    name = directory / "fig9_modular_tower_and_voronoi"
    fig.savefig(name.with_suffix(".pdf"), bbox_inches="tight",
                metadata={"CreationDate": None, "ModDate": None})
    fig.savefig(name.with_suffix(".png"), bbox_inches="tight", dpi=200)
    plt.close(fig)
    print("Verified 30 cells and rendered", name)


if __name__ == "__main__":
    main()
