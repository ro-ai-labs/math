"""Generate Publication Vector Figure 9 for Paper 07 (fig9_modular_tower_and_voronoi.pdf).

Left panel (a): Exact 45-disk Voronoi diamond covering of V(2(1+i)) = {|x| + |y| <= 2}
  with D_4 dihedral orbits of the 9 octant disks (5 zero-error families + 4 contraction
  families for N(c) >= 100) and the 30-leaf XY/UV BSP partition of the fundamental octant T.
Right panel (b): Modular-Curve Sczech Tower parabolic rank dim Psi_N(Gamma_0(2N)) vs
  total genus g(X_0(2N)) across N in {5, 7, 11, 13, 29, 37}, illustrating Borisov-Gunnells
  L(f, 1) != 0 selection (excluding rank-1 E_58a1 at N=29 and E_37a1 at N=37), with an
  inset showing exact Birch-Stevens proportionality for Phi_{E_14a1}^- and Phi_{E_11a1}^-.
"""
from __future__ import annotations

import json
import math
import os
from pathlib import Path
import sys

os.environ.setdefault("MPLCONFIGDIR", "/tmp/matplotlib_paper7")

import matplotlib
matplotlib.use("Agg")
import matplotlib.patches as patches
import matplotlib.pyplot as plt

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "python" / "src"))

from ecdlp_barriers.modular_tower import OCTANT_BSP_LEAVES, OCTANT_VORONOI_DISKS


def _d4_orbit(cx: float, cy: float) -> list[tuple[float, float]]:
    pts = set()
    for sx in (1.0, -1.0):
        for sy in (1.0, -1.0):
            pts.add((round(sx * cx, 10), round(sy * cy, 10)))
            pts.add((round(sx * cy, 10), round(sy * cx, 10)))
    return sorted(pts)


def main() -> None:
    audit_path = ROOT / "python" / "results" / "modular_curve_reciprocity_tower_audit.json"
    data = json.loads(audit_path.read_text(encoding="utf-8"))

    plt.rcParams.update({"font.family": "serif", "font.size": 9.2})
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.6, 4.7), dpi=300)

    # --- Left Panel (a): 45-Disk Voronoi Diamond & 30-Leaf Octant BSP ---
    # Draw full diamond boundary |x| + |y| = 2
    diamond = patches.Polygon(
        [(2, 0), (0, 2), (-2, 0), (0, -2)],
        closed=True, facecolor="#f8f9f9", edgecolor="#1c2833", linewidth=1.6, zorder=1,
    )
    ax1.add_patch(diamond)

    # Disk color groups: zero-error (cool blue/teal), |C|=1 (amber), even cusp (crimson)
    disk_styles = {
        "D1":    ("#2e86c1", 0.16, "#1b4f72", 1.1, "Zero-error disks ($D_1, D_{\\mathrm{odd}}, D_5, D_9^{\\mathrm{ax}}, D_8^{(0)}$)"),
        "D_odd": ("#2e86c1", 0.15, "#1b4f72", 0.9, None),
        "D5":    ("#17a589", 0.14, "#117864", 0.85, None),
        "D9ax":  ("#17a589", 0.14, "#117864", 0.85, None),
        "D8_0":  ("#17a589", 0.14, "#117864", 0.85, None),
        "D9dg":  ("#d68910", 0.22, "#9a7d0a", 1.0, r"$|C|=1$ isometric disks ($D_9^{\mathrm{dg}}, D_8^{(1)}$; $N(c)\geq 100$)"),
        "D8_1":  ("#d68910", 0.22, "#9a7d0a", 1.0, None),
        "De_d":  ("#c0392b", 0.24, "#922b21", 1.0, r"Even-cusp unipotent disks ($D_e^d, D_e^a$; $N(c)\geq 100$)"),
        "De_a":  ("#c0392b", 0.24, "#922b21", 1.0, None),
    }

    seen_labels = set()
    for name, (cx_f, cy_f, r2_f) in OCTANT_VORONOI_DISKS.items():
        fc, alpha, ec, lw, lbl = disk_styles[name]
        rad = math.sqrt(float(r2_f))
        for (px, py) in _d4_orbit(float(cx_f), float(cy_f)):
            use_lbl = lbl if (lbl is not None and lbl not in seen_labels) else None
            if use_lbl:
                seen_labels.add(use_lbl)
            circ = patches.Circle(
                (px, py), rad, facecolor=fc, alpha=alpha, edgecolor=ec,
                linewidth=lw, zorder=2, label=use_lbl,
            )
            circ.set_clip_path(diamond)
            ax1.add_patch(circ)

    # Highlight fundamental octant T (also used as clip path for BSP leaves)
    octant = patches.Polygon(
        [(0, 0), (2, 0), (1, 1)], closed=True,
        facecolor="none", edgecolor="#000000", linewidth=1.7, linestyle="--", zorder=5,
        label=r"Fundamental octant $T$ (30-leaf XY/UV BSP)",
    )
    ax1.add_patch(octant)

    # Overlay the exact 30-leaf XY/UV BSP clipped cleanly to fundamental octant T
    for (kind, a0, a1, b0, b1, _name) in OCTANT_BSP_LEAVES:
        fa0, fa1, fb0, fb1 = float(a0), float(a1), float(b0), float(b1)
        if kind == "XY":
            verts = [(fa0, fb0), (fa1, fb0), (fa1, fb1), (fa0, fb1)]
        else:
            verts = [
                ((fa0 + fb0) / 2, (fa0 - fb0) / 2),
                ((fa1 + fb0) / 2, (fa1 - fb0) / 2),
                ((fa1 + fb1) / 2, (fa1 - fb1) / 2),
                ((fa0 + fb1) / 2, (fa0 - fb1) / 2),
            ]
        poly = patches.Polygon(
            verts, closed=True, facecolor="none", edgecolor="#2c3e50",
            linewidth=0.55, alpha=0.82, zorder=4,
        )
        poly.set_clip_path(octant)
        ax1.add_patch(poly)
    ax1.text(0.84, 0.24, r"$T$", fontsize=11, fontweight="bold", color="#000000", zorder=6)

    ax1.set_xlim(-2.15, 2.15)
    ax1.set_ylim(-2.15, 2.15)
    ax1.set_aspect("equal", "box")
    ax1.set_title(r"(a) 45-Disk Covering of $\mathcal{V}(2(1+i))$ & 30-Leaf BSP", fontsize=10.2, pad=8)
    ax1.set_xlabel(r"$\mathrm{Re}(a/c)$", fontsize=9.2)
    ax1.set_ylabel(r"$\mathrm{Im}(a/c)$", fontsize=9.2)
    ax1.grid(True, linestyle=":", alpha=0.4)
    ax1.legend(loc="lower left", fontsize=6.8, frameon=True, framealpha=0.94)

    # --- Right Panel (b): Modular-Curve Tower Parabolic Ranks & BSD Selection ---
    levels = [7, 11, 13, 29, 37]
    # Exact genera of X_0(2N) for N in {7, 11, 13, 29, 37}:
    # g(X_0(14))=1, g(X_0(22))=2, g(X_0(26))=2, g(X_0(58))=6, g(X_0(74))=8
    genera_2N = [1, 2, 2, 6, 8]
    # Exact rank-0 odd+even? Here dim S_2^{L!=0}(Gamma_0(2N)) vs dim Psi_N (parabolic odd/minus subspace)
    bsd = data["part2_riemann_roch_and_bsd_selection"]["bsd_selection_levels"]
    parab_dims = [bsd[str(N)]["parabolic_dim"] for N in levels]
    # Total rank-0 new+old genus dim (excluding rank-1 E_58a1 at N=29 -> 6-1=5, and excluding rank-1 E_37a1 oldforms at N=37 -> 8-2=6)
    x_pos = list(range(len(levels)))
    w = 0.34

    bars1 = ax2.bar(
        [x - w / 2 for x in x_pos], genera_2N, width=w,
        color="#d5dbdb", edgecolor="#566573", linewidth=1.0,
        label=r"Total cusp genus $g(X_0(2N)) = \dim S_2(\Gamma_0(2N))$",
    )
    bars2 = ax2.bar(
        [x + w / 2 for x in x_pos], parab_dims, width=w,
        color="#1f618d", edgecolor="#154360", linewidth=1.0,
        label=r"Sczech parabolic image $\dim \Psi_N(\Gamma_0(2N))$",
    )

    for b, val in zip(bars1, genera_2N):
        ax2.text(b.get_x() + b.get_width() / 2, val + 0.16, str(val), ha="center", va="bottom", fontsize=8.2, color="#424949")
    for b, val in zip(bars2, parab_dims):
        ax2.text(b.get_x() + b.get_width() / 2, val + 0.16, str(val), ha="center", va="bottom", fontsize=8.2, fontweight="bold", color="#154360")

    # Annotate rank-1 exclusions at N=29 and N=37 cleanly without overlapping bars
    ax2.annotate(
        r"Excludes rk-1 $E_{58a1}$",
        xy=(3 + w / 2, 3.25), xytext=(2.05, 6.75),
        arrowprops=dict(arrowstyle="->", color="#b03a2e", lw=1.15),
        fontsize=7.6, color="#922b21", fontweight="bold",
        bbox=dict(boxstyle="round,pad=0.2", fc="white", ec="#e6b0aa", lw=0.6, alpha=0.95),
    )
    ax2.annotate(
        r"Excludes rk-1 $E_{37a1}$" + "\n" + r"Captures rk-0 $E_{37b1}$",
        xy=(4 + w / 2, 5.25), xytext=(2.48, 8.25),
        arrowprops=dict(arrowstyle="->", color="#b03a2e", lw=1.15),
        fontsize=7.6, color="#922b21", fontweight="bold",
        bbox=dict(boxstyle="round,pad=0.22", fc="white", ec="#e6b0aa", lw=0.6, alpha=0.95),
    )

    ax2.set_xticks(x_pos)
    ax2.set_xticklabels([f"$N={N}$\n($\\Gamma_0({2*N})$)" for N in levels], fontsize=8.4)
    ax2.set_ylim(0, 10.2)
    ax2.set_ylabel("Dimension over $\\mathbb{Q}$", fontsize=9.2)
    ax2.set_title(r"(b) Modular-Curve Tower $\Psi_N$ & $L(f,1)\neq 0$ Selection", fontsize=10.2, pad=8)
    ax2.grid(True, axis="y", linestyle=":", alpha=0.5)
    ax2.legend(loc="upper left", fontsize=7.5, frameon=True, framealpha=0.95)

    # Inset: Birch-Stevens exact linear proportionality for E_14a1 and E_11a1
    ax_in = ax2.inset_axes([0.11, 0.36, 0.39, 0.36])
    e14_rows = data["part2_modular_symbols_and_congruences"]["modular_symbols"]["E_14a1"]["birch_stevens_lvalues"]
    e11_rows = data["part2_modular_symbols_and_congruences"]["modular_symbols"]["E_11a1"]["birch_stevens_lvalues"]
    x14 = [abs(r["birch_stevens_int"]) for r in e14_rows]
    y14 = [float(r["sqrt_D_L_1"]) for r in e14_rows]
    x11 = [abs(r["birch_stevens_int"]) for r in e11_rows]
    y11 = [float(r["sqrt_D_L_1"]) for r in e11_rows]
    c14 = float(data["part2_modular_symbols_and_congruences"]["modular_symbols"]["E_14a1"]["birch_stevens_constant"])
    c11 = float(data["part2_modular_symbols_and_congruences"]["modular_symbols"]["E_11a1"]["birch_stevens_constant"])

    ax_in.plot([0, 20], [0, 20 * c14], color="#1b4f72", lw=1.0, alpha=0.75)
    ax_in.plot([0, 6], [0, 6 * c11], color="#1e8449", lw=1.0, linestyle="--", alpha=0.75)
    ax_in.scatter(x14, y14, s=22, color="#1b4f72", marker="o", zorder=4, label=r"$E_{14a1}$")
    ax_in.scatter(x11, y11, s=24, color="#1e8449", marker="s", zorder=4, label=r"$E_{11a1}$")
    ax_in.set_title("Birch\u2013Stevens (30-digit fit)", fontsize=7.3, pad=3)
    ax_in.set_xlabel(r"$|\mathrm{BS}_D(\Phi_E^-)|$", fontsize=6.8, labelpad=1)
    ax_in.set_ylabel(r"$\epsilon_2\sqrt{|D|}L(E_D,1)$", fontsize=6.8, labelpad=2)
    ax_in.tick_params(labelsize=6.4)
    ax_in.grid(True, linestyle=":", alpha=0.4)
    ax_in.legend(loc="lower right", fontsize=6.4, frameon=True, framealpha=0.9)

    plt.tight_layout()
    out_pdf = ROOT / "preprints" / "07-modular-curve-reciprocity-tower" / "figures" / "fig9_modular_tower_and_voronoi.pdf"
    out_pdf.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(out_pdf, format="pdf", bbox_inches="tight")
    plt.close(fig)
    print(f"Wrote publication figure {out_pdf} ({out_pdf.stat().st_size} bytes)")


if __name__ == "__main__":
    main()
