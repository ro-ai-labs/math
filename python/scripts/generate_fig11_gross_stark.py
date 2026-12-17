"""Generate Figure 11 for Paper 09:
(a) Centered palindromic p-adic Newton polygons of flagship non-abelian Gross-Stark p-units
    (D_8, D_12, D_16 5-segment, and D_20 quintic);
(b) Multi-prime co-generation landscape of all 16 certified Gross-Stark p-units across 13 real
    quadratic fields (highlighting D=377 quadruple bridge and Paper 08 E_14a1 co-generation).
"""
from __future__ import annotations

import json
from pathlib import Path
import sys

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Patch
from matplotlib.lines import Line2D

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "python" / "src"))

from ecdlp_barriers.overconvergent_sczech import padic_val


def lower_convex_hull(coeffs_desc: list[int], p: int) -> tuple[list[tuple[int, int]], list[tuple[int, int]]]:
    """Return (all_pts, hull_pts) with x = i - d centered at 0 for palindromic Q(w) of deg 2d."""
    asc = list(reversed(coeffs_desc))
    d = (len(asc) - 1) // 2
    pts = [(i - d, padic_val(c, p)) for i, c in enumerate(asc) if c != 0]
    hull: list[tuple[int, int]] = []
    for pt in pts:
        while len(hull) >= 2:
            x1, y1 = hull[-2]
            x2, y2 = hull[-1]
            x3, y3 = pt
            if (y2 - y1) * (x3 - x2) >= (y3 - y2) * (x2 - x1):
                hull.pop()
            else:
                break
        hull.append(pt)
    return pts, hull


def main() -> None:
    audit_path = ROOT / "python" / "results" / "overconvergent_eisenstein_gross_stark_audit.json"
    data = json.loads(audit_path.read_text(encoding="utf-8"))
    units = {u["id"]: u for u in data["act3_projected_gross_stark_units"]}

    plt.rcParams.update({
        "font.family": "serif",
        "font.size": 9.5,
        "axes.titlesize": 10.5,
        "axes.labelsize": 9.5,
        "xtick.labelsize": 8.5,
        "ytick.labelsize": 8.5,
        "legend.fontsize": 8.2,
    })

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.6, 4.7), gridspec_kw={"width_ratios": [1.05, 1.25]})
    fig.subplots_adjust(left=0.06, right=0.985, top=0.88, bottom=0.14, wspace=0.26)

    # -------------------------------------------------------------------------
    # Panel (a): Centered Palindromic Newton Polygons (Q(w) = w^{2d} Q(w^{-1}))
    # -------------------------------------------------------------------------
    flagships = [
        ("p3_D905", r"$D=905\ (p=3,\ D_{16},\ \deg 8,\ 3^5)$", "#1b5e91", "o", 2.2),
        ("p5_D817", r"$D=817\ (p=5,\ D_{20},\ \deg 10,\ 5^2)$", "#c0392b", "s", 2.0),
        ("p7_D321", r"$D=321\ (p=7,\ D_{12},\ \deg 6,\ 7^2)$", "#2e7d32", "^", 1.9),
        ("p5_D377", r"$D=377\ (p=5,\ D_{8},\ \deg 4,\ 5^1)$", "#8e44ad", "D", 1.8),
    ]

    ax1.axvline(0, color="#bbbbbb", linestyle=":", linewidth=1.0, zorder=1)
    for uid, label, color, marker, lw in flagships:
        u = units[uid]
        Q = u["Q_palindromic"]
        p = u["p"]
        _, hull = lower_convex_hull(Q, p)
        xs = [pt[0] for pt in hull]
        ys = [pt[1] for pt in hull]
        ax1.plot(xs, ys, color=color, linewidth=lw, marker=marker, markersize=5.8,
                 label=label, zorder=3, markeredgecolor="white", markeredgewidth=0.6)

    # Annotate key root valuations cleanly inside open whitespace (zero overlaps)
    ax1.annotate("5-segment hull\nroot val. $\\pm 3, \\pm 1, 0$",
                 xy=(3.5, 3.5), xytext=(1.2, 2.95),
                 fontsize=7.8, color="#1b5e91", ha="center",
                 arrowprops=dict(arrowstyle="->", color="#1b5e91", lw=0.95))
    ax1.annotate("6 unit roots\n(val. $0$)",
                 xy=(0.0, 0.05), xytext=(0.0, 1.45),
                 fontsize=7.8, color="#c0392b", ha="center",
                 arrowprops=dict(arrowstyle="->", color="#c0392b", lw=0.95))
    ax1.annotate("$v_5(\\mathrm{lc})=2$",
                 xy=(4.95, 1.92), xytext=(4.35, 0.55),
                 fontsize=7.8, color="#c0392b", ha="center",
                 arrowprops=dict(arrowstyle="->", color="#c0392b", lw=0.95))

    ax1.set_title("(a) Palindromic $p$-adic Newton Polygons of $Q(w)$", pad=8, fontweight="bold")
    ax1.set_xlabel(r"Centered monomial index $i - d$ (palindromic mirror at $0$)")
    ax1.set_ylabel(r"$p$-adic valuation $v_p(a_i)$")
    ax1.set_xlim(-5.5, 5.5)
    ax1.set_ylim(-0.35, 6.25)
    ax1.set_xticks(range(-5, 6))
    ax1.set_yticks(range(0, 6))
    ax1.grid(True, linestyle="--", alpha=0.28)
    ax1.legend(loc="upper center", frameon=True, framealpha=0.95, edgecolor="#cccccc", fontsize=7.6)

    # -------------------------------------------------------------------------
    # Panel (b): Multi-Prime Co-Generation Across All 13 Real Quadratic Fields
    # -------------------------------------------------------------------------
    # Group 16 units by discriminant D (sorted ascending)
    disc_list = sorted({u["D"] for u in data["act3_projected_gross_stark_units"]})
    y_pos = {D: idx for idx, D in enumerate(disc_list)}
    gal_deg = {"D_8": 8, "D_12": 12, "D_16": 16, "D_8 x C_2": 16, "D_20": 20}
    p_colors = {3: "#1b5e91", 5: "#d35400", 7: "#2e7d32"}
    p_markers = {3: "o", 5: "s", 7: "^"}
    p08_discs = {321, 377, 545, 745}

    # Subtle background bands for D=377 quadruple bridge & Paper 08 co-generation
    for D in disc_list:
        yi = y_pos[D]
        if D == 377:
            ax2.axhspan(yi - 0.42, yi + 0.42, color="#fff3cd", alpha=0.85, zorder=0)
        elif D in p08_discs:
            ax2.axhspan(yi - 0.42, yi + 0.42, color="#e8f5e9", alpha=0.65, zorder=0)

    # Plot horizontal stems from 0 to EXACT field degree [K(w):Q] + vertically offset prime markers
    by_D: dict[int, list[dict]] = {D: [] for D in disc_list}
    for u in data["act3_projected_gross_stark_units"]:
        by_D[u["D"]].append(u)

    for D in disc_list:
        yi = y_pos[D]
        ul = sorted(by_D[D], key=lambda item: item["p"])
        max_deg = max(gal_deg[u["paper_classification"]["galois_over_Q"]] for u in ul)
        ax2.plot([0, max_deg], [yi, yi], color="#d0d0d0", linewidth=1.2, zorder=1)
        # Keep x-coordinate EXACTLY at [K(w):Q]; separate co-generated primes with small VERTICAL offsets
        n_u = len(ul)
        for k_i, u in enumerate(ul):
            p = u["p"]
            deg_val = gal_deg[u["paper_classification"]["galois_over_Q"]]
            dy = 0.0 if n_u == 1 else (k_i - (n_u - 1) / 2.0) * 0.23
            ax2.scatter(
                [deg_val], [yi + dy],
                color=p_colors[p], marker=p_markers[p], s=48,
                edgecolors="white", linewidths=0.7, zorder=4,
            )
        # Clean right-hand Galois label
        g_raw = ul[0]["paper_classification"]["galois_over_Q"]
        g_lbl = g_raw.replace("_", "_{") + "}" if "_" in g_raw and "x" not in g_raw else g_raw
        if g_raw == "D_8 x C_2":
            g_tex = r"$D_8\!\times\!C_2$"
        else:
            g_tex = f"${g_lbl}$"
        extra = ""
        if D == 377:
            extra = "  [3,5,7 + $E_{14a1}$]"
        elif D in p08_discs:
            extra = "  [+ $E_{14a1}$]"
        elif D == 777:
            extra = "  (subfield)"
        x_lbl = max_deg + 0.55
        ax2.text(x_lbl, yi, f"{g_tex}{extra}", va="center", ha="left", fontsize=7.6, color="#222222")

    ax2.set_yticks(range(len(disc_list)))
    ax2.set_yticklabels([f"$D={D}$" for D in disc_list])
    ax2.set_xlim(0, 27.6)
    ax2.set_xticks([4, 8, 12, 16, 20])
    ax2.set_ylim(-0.7, len(disc_list) - 0.3)
    ax2.set_xlabel(r"Generated field degree $[K(w):\mathbb{Q}]$")
    ax2.set_title("(b) 16 Projected Gross\u2013Stark $p$-Units Across 13 Fields", pad=8, fontweight="bold")
    ax2.grid(True, axis="x", linestyle="--", alpha=0.28)

    legend_handles = [
        Line2D([0], [0], marker="o", color="w", label=r"$p=3\ (X_1(6)\to\Gamma_0(6))$", markerfacecolor=p_colors[3], markersize=6.8),
        Line2D([0], [0], marker="s", color="w", label=r"$p=5\ (X_1(5)\to\Gamma_0(10))$", markerfacecolor=p_colors[5], markersize=6.8),
        Line2D([0], [0], marker="^", color="w", label=r"$p=7\ (X_1(7)\to\Gamma_0(14))$", markerfacecolor=p_colors[7], markersize=6.8),
        Patch(facecolor="#fff3cd", edgecolor="#d4b106", label="Quadruple bridge ($D=377$)"),
        Patch(facecolor="#e8f5e9", edgecolor="#66bb6a", label="Paper 08 $E_{14a1}$ co-gen."),
    ]
    ax2.legend(handles=legend_handles, loc="lower right", frameon=True, framealpha=0.95, edgecolor="#cccccc", fontsize=7.3)

    out_pdf = ROOT / "preprints" / "explicit-class-field-theory" / "09-overconvergent-eisenstein-gross-stark" / "figures" / "fig11_overconvergent_gross_stark.pdf"
    out_pdf.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(out_pdf, format="pdf", dpi=300)
    print(f"Wrote Figure 11 to {out_pdf}")


if __name__ == "__main__":
    main()
