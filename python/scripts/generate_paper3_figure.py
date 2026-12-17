#!/usr/bin/env python3
"""
Generate publication-quality vector Figure 5 (PDF + PNG preview) for Paper 3:
  "Universal Elliptic Sczech 1-Cocycles, Pure-Integer D = -7 Reciprocity,
   and Complete O(log ||gamma||) Linking Formulas for All Arithmetic Two-Bridge Links"

Outputs in preprints/automorphic-cohomology/03-universal-bianchi-sczech-cocycles/figures/:
  - fig5_universal_two_bridge_links.pdf (+ .png)

Every plotted point is read directly from the certified deterministic JSON artifacts:
  - results/universal_sczech_and_two_bridge_audit.json
  - results/bianchi_homomorphisms_and_knots_audit.json
"""
from __future__ import annotations

import json
import math
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

PKG_DIR = Path(__file__).resolve().parent.parent
RES_DIR = PKG_DIR / "results"
FIG_DIR = PKG_DIR.parent / "preprints" / "automorphic-cohomology" / "03-universal-bianchi-sczech-cocycles" / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.serif": ["DejaVu Serif", "Computer Modern Roman", "Times New Roman"],
    "mathtext.fontset": "cm",
    "font.size": 9.5,
    "axes.titlesize": 10.2,
    "axes.labelsize": 9.3,
    "xtick.labelsize": 8.4,
    "ytick.labelsize": 8.4,
    "legend.fontsize": 7.8,
    "axes.linewidth": 0.8,
    "lines.linewidth": 1.6,
    "lines.markersize": 5.2,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
})

C_NAVY = "#1A365D"
C_BLUE = "#005A9C"
C_ORANGE = "#D95F02"
C_TEAL = "#1B9E77"
C_PURPLE = "#7570B3"
C_CRIMSON = "#C02942"
C_SLATE = "#4A5568"
C_GOLD = "#C88A00"


def make_fig5_universal_two_bridge_links() -> None:
    p3 = json.loads((RES_DIR / "universal_sczech_and_two_bridge_audit.json").read_text(encoding="utf-8"))
    p2 = json.loads((RES_DIR / "bianchi_homomorphisms_and_knots_audit.json").read_text(encoding="utf-8"))

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.8, 4.15), gridspec_kw={"width_ratios": [1.18, 1.0]})

    # --- Panel (a): Complete O(log ||gamma||) scaling across ALL 4 arithmetic 2-bridge links + Borromean ---
    sc_p2 = p2["hyperbolic_links_verification"]["scaling"]
    sc_62 = p3["two_bridge_links_verification"]["scaling_6_2_2"]
    sc_63 = p3["two_bridge_links_verification"]["scaling_6_3_2"]

    series = [
        (
            r"$4_1 = S(5,3)$ ($\mathbb{Z}[\omega]$, 4-term $\mathcal{J}_{-3}$)",
            [r["pow_bits"] for r in sc_p2["figure_eight"]],
            [r["euc_divisions"] for r in sc_p2["figure_eight"]],
            C_BLUE,
            "o",
        ),
        (
            r"$5_1^2 = S(8,3)$ ($\mathbb{Z}[i]$, 2-term $\mathcal{K}_{-4}$)",
            [r["pow_bits"] for r in sc_p2["whitehead_link"]],
            [r["euc_divisions"] for r in sc_p2["whitehead_link"]],
            C_TEAL,
            "s",
        ),
        (
            r"$6_2^2 = S(10,3)$ ($\mathbb{Z}[\omega]$, 4-term $\mathcal{J}_{-3}$ + $J_\theta$)",
            [r["bits_pow_m"] for r in sc_62],
            [r["total_divisions"] for r in sc_62],
            C_ORANGE,
            "^",
        ),
        (
            r"$6_3^2 = S(12,5)$ ($\mathcal{O}_{-7}$, 3-term $\mathcal{K}_{-7}$ + $J_{\tau_7}$)",
            [r["bits_pow_m"] for r in sc_63],
            [r["total_divisions"] for r in sc_63],
            C_CRIMSON,
            "D",
        ),
        (
            r"$6_2^3$ Borromean ($\mathbb{Z}[i]$, 2-term $\mathcal{K}_{-4}$ + $M_3$)",
            [r["pow_bits"] for r in sc_p2["borromean_rings"]],
            [r["euc_divisions"] for r in sc_p2["borromean_rings"]],
            C_PURPLE,
            "v",
        ),
    ]

    for label, xs, ys, col, mk in series:
        pairs = sorted(zip(xs, ys))
        sx = np.array([p[0] for p in pairs], dtype=float)
        sy = np.array([p[1] for p in pairs], dtype=float)
        ax1.loglog(sx, sy, marker=mk, color=col, linewidth=1.55, markersize=5.2, label=label, alpha=0.93)

    # Reference linear O(B) guide lines
    b_ref = np.logspace(1.3, 3.55, 80)
    ax1.loglog(b_ref, 3.0 * b_ref, "--", color=C_SLATE, linewidth=0.9, alpha=0.55)
    ax1.loglog(b_ref, 14.5 * b_ref, ":", color=C_SLATE, linewidth=0.9, alpha=0.55)
    ax1.text(280, 280 * 1.95, r"slope $1$ ($O(\log\|\gamma^m\|)$)", fontsize=7.6, color=C_SLATE, rotation=24)

    ax1.set_title(r"(a) Exact $O(\log\|\gamma\|)$ Linking: All 4 Arithmetic 2-Bridge Links", fontweight="bold", pad=10)
    ax1.set_xlabel(r"Exact coordinate bit-length $B(\gamma^m) = 1 + \lfloor\log_2 H(\gamma^m)\rfloor$")
    ax1.set_ylabel(r"Total ring divisions (all components)")
    ax1.grid(True, which="major", linestyle=":", linewidth=0.55, alpha=0.6)
    ax1.legend(loc="upper left", frameon=True, framealpha=0.93, edgecolor="#CBD5E0", borderpad=0.45)

    # --- Panel (b): Universal G_2*-corrected Sczech 1-cocycle verification across h_K in {1,2,3} & non-CM ---
    curves = p3["universal_g2star_sczech_cocycle"]["curves"]
    labels = [c["label"] for c in curves]
    digits = [-math.log10(max(c["max_cocycle_err"], 1e-42)) for c in curves]
    bar_colors = [C_BLUE, C_BLUE, C_BLUE, C_TEAL, C_ORANGE, C_PURPLE]
    y_pos = np.arange(len(labels))

    bars = ax2.barh(y_pos, digits, height=0.56, color=bar_colors, edgecolor=C_NAVY, linewidth=0.7, alpha=0.88)
    ax2.axvline(35.0, color=C_CRIMSON, linestyle="--", linewidth=1.05, alpha=0.75, label=r"$10^{-35}$ threshold")
    ax2.set_yticks(y_pos)
    ax2.set_yticklabels(labels, fontsize=8.3)
    ax2.set_ylim(7.15, -0.55)
    ax2.set_xlim(0, 61.0)
    ax2.set_xlabel(r"Verified accuracy $-\log_{10}(\max|\Delta\Phi_{\mathrm{Scz}}|)$ (digits)")
    ax2.set_title(r"(b) Universal $G_2^*$-Corrected Sczech Cocycle ($h_K \in \{1,2,3\}$ & Non-CM)", fontweight="bold", pad=10)
    ax2.grid(True, axis="x", linestyle=":", linewidth=0.55, alpha=0.6)

    for bar, c, dig in zip(bars, curves, digits):
        ax2.text(
            dig + 0.8,
            bar.get_y() + bar.get_height() / 2.0,
            f"{dig:.1f}d  " + r"($|G_2^*|$=" + f"{c['abs_G2_star']:.2f})",
            va="center",
            ha="left",
            fontsize=7.4,
            color=C_NAVY,
        )

    # Crisp summary inset box in clean space below bars
    cusp7 = p3["o7_cusp_and_h1_certificate"]
    inset_txt = (
        "Pure-Eisenstein Exactness ($\\ker\\partial = 0$):\n"
        r"$\Gamma(2\theta)\!:\ 20/20$  |  $\Gamma(2(1{+}i))\!:\ 12/12$" + "\n"
        + r"$\Gamma(2\tau_7)\!:\ "
        + f"{cusp7['cusp_boundary_rank']}/{cusp7['num_cusps']}"
        + r"$ ($|\det| = 2^{27}$)"
    )
    ax2.text(
        0.025,
        0.035,
        inset_txt,
        transform=ax2.transAxes,
        fontsize=7.3,
        va="bottom",
        ha="left",
        bbox=dict(boxstyle="round,pad=0.35", facecolor="#F7FAFC", edgecolor="#A0AEC0", linewidth=0.75),
    )
    ax2.legend(loc="lower right", frameon=True, framealpha=0.92, edgecolor="#CBD5E0", fontsize=7.4)

    plt.tight_layout(pad=1.2)
    pdf_path = FIG_DIR / "fig5_universal_two_bridge_links.pdf"
    png_path = FIG_DIR / "fig5_universal_two_bridge_links.png"
    fig.savefig(pdf_path, format="pdf", bbox_inches="tight")
    fig.savefig(png_path, format="png", dpi=220, bbox_inches="tight")
    plt.close(fig)
    print(f"Saved {pdf_path} and {png_path}")


if __name__ == "__main__":
    make_fig5_universal_two_bridge_links()
