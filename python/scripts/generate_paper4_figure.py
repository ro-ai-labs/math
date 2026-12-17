#!/usr/bin/env python3
"""
Generate publication-quality vector Figure 6 (PDF + PNG preview) for Paper 4:
  "Cup Products of Pure-Integer Elliptic Sczech Cocycles into Cuspidal Bianchi
   Cohomology and Direct Bar-Resolution Hecke Extraction"

Outputs in preprints/automorphic-cohomology/04-bianchi-sczech-cup-products-cuspidal/figures/:
  - fig6_bianchi_sczech_cup_products.pdf (+ .png)

Every plotted value is read directly from the certified deterministic JSON artifact:
  - results/bianchi_sczech_cup_products_audit.json
"""
from __future__ import annotations

import json
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
from matplotlib.lines import Line2D
from matplotlib.patches import Patch
import matplotlib.pyplot as plt
import numpy as np

PKG_DIR = Path(__file__).resolve().parent.parent
RES_DIR = PKG_DIR / "results"
FIG_DIR = PKG_DIR.parent / "preprints" / "automorphic-cohomology" / "04-bianchi-sczech-cup-products-cuspidal" / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.serif": ["DejaVu Serif", "Computer Modern Roman", "Times New Roman"],
    "mathtext.fontset": "cm",
    "font.size": 9.3,
    "axes.titlesize": 10.0,
    "axes.labelsize": 9.1,
    "xtick.labelsize": 8.0,
    "ytick.labelsize": 8.2,
    "legend.fontsize": 7.6,
    "axes.linewidth": 0.8,
    "lines.linewidth": 1.55,
    "lines.markersize": 5.4,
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
C_LIGHT = "#CBD5E0"
C_GOLD = "#C88A00"


def make_fig6_bianchi_cup_products() -> None:
    data = json.loads((RES_DIR / "bianchi_sczech_cup_products_audit.json").read_text(encoding="utf-8"))

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.4, 4.55), gridspec_kw={"width_ratios": [1.18, 1.0]})

    # --- Panel (a): 11-Manifold Cross-Field Cuspidal Hit & Parity / Boundary Scorecard ---
    all_recs = data["zi_manifolds"] + data["zw_manifolds"] + data["o7_manifolds"]
    labels = []
    tot_cusp = []
    l_plus = []
    hits = []
    ring_cols = []
    bdry_tags = []

    ring_short = {"Z[i]": r"$\mathbb{Z}[i]$", "Z[omega]": r"$\mathbb{Z}[\omega]$", "O_{-7}": r"$\mathcal{O}_{-7}$"}
    ring_col_map = {"Z[i]": C_BLUE, "Z[omega]": C_ORANGE, "O_{-7}": C_TEAL}
    pretty_lvl = {
        "3": "3",
        "4+i": "4+i",
        "5+4i": "5+4i",
        "7": "7",
        "7+2i": "7+2i",
        "5": "5",
        "6+omega": r"6+\omega",
        "1-2*tau_7": r"\sqrt{-7}",
        "1+2*tau_7": r"1+2\tau_7",
        "3-2*tau_7": r"3-2\tau_7",
    }

    for r in all_recs:
        tag = "*" if r["prime_type"] == "inert" else ""
        pl = pretty_lvl.get(r["level_label"], r["level_label"])
        labels.append(f"{ring_short[r['ring']]}: ${pl}${tag}")
        tot_cusp.append(r["b1_cusp"])
        l_plus.append(r.get("h1_cusp_L_plus", None))
        hits.append(r["cusp_hit"])
        ring_cols.append(ring_col_map[r["ring"]])
        bdry_tags.append(f"{r['rk_bdry']}/{r['max_bdry']}")

    y = np.arange(len(all_recs))
    h_bar = 0.62

    # Background bar: total b_1^cusp
    ax1.barh(y, tot_cusp, height=h_bar, color="#E2E8F0", edgecolor="#94A3B8", linewidth=0.75, label=r"Total $b_1^{\mathrm{cusp}} = \dim H^2_{\mathrm{cusp}}$")

    # Optional hatched overlay for Z[i] L* = +1 parity bound
    l_drawn = False
    for yi, lp in zip(y, l_plus):
        if lp is not None:
            ax1.barh(
                yi,
                lp,
                height=h_bar,
                facecolor="none",
                edgecolor=C_NAVY,
                hatch="///",
                linewidth=0.75,
                alpha=0.55,
                label=r"$\mathbb{Z}[i]$ parity ceiling $H^2_{\mathrm{cusp}}(L{=}+1)$" if not l_drawn else None,
            )
            l_drawn = True

    # Foreground bar: certified Sczech cup-product cuspidal hits
    ax1.barh(y, hits, height=h_bar * 0.72, color=ring_cols, edgecolor=C_NAVY, linewidth=0.75, alpha=0.92)

    legend_handles_a = [
        Patch(facecolor="#E2E8F0", edgecolor="#94A3B8", linewidth=0.75, label=r"Total $b_1^{\mathrm{cusp}} = \dim H^2_{\mathrm{cusp}}$"),
        Patch(facecolor="none", edgecolor=C_NAVY, hatch="///", linewidth=0.75, alpha=0.65, label=r"$\mathbb{Z}[i]$ parity ceiling $H^2_{\mathrm{cusp}}(L{=}+1)$"),
        Patch(facecolor=C_BLUE, edgecolor=C_NAVY, linewidth=0.75, label=r"$\mathbb{Z}[i]$ Sczech cups (hit)"),
        Patch(facecolor=C_ORANGE, edgecolor=C_NAVY, linewidth=0.75, label=r"$\mathbb{Z}[\omega]$ $\mathcal{J}_{-3}$ cups (hit)"),
        Patch(facecolor=C_TEAL, edgecolor=C_NAVY, linewidth=0.75, label=r"$\mathcal{O}_{-7}$ Sczech cups (hit)"),
    ]

    for yi, r, bt in zip(y, all_recs, bdry_tags):
        full_flag = " (100%)" if r["cusp_hit"] == r["b1_cusp"] and r["b1_cusp"] > 0 else ""
        txt = f"{r['cusp_hit']}/{r['b1_cusp']}{full_flag}  [bdry {bt}]"
        xpos = max(r["b1_cusp"], r["cusp_hit"]) + 0.35
        ax1.text(xpos, yi, txt, va="center", ha="left", fontsize=7.2, color=C_NAVY, fontweight="bold" if full_flag else "normal")

    ax1.set_yticks(y)
    ax1.set_yticklabels(labels, fontsize=8.0)
    ax1.invert_yaxis()
    ax1.set_xlim(0, 31.8)
    ax1.set_xlabel(r"Dimension in $H^2_{\mathrm{cusp}}(\Gamma, \mathbb{Q})$  (* = inert prime: exact $-1$ boundary drop)")
    ax1.set_title(r"(a) Universal Sczech Cup-Product Hits Across $D \in \{-3, -4, -7\}$", fontweight="bold", pad=10)
    ax1.grid(True, axis="x", linestyle=":", linewidth=0.55, alpha=0.6)
    ax1.legend(handles=legend_handles_a, loc="lower right", frameon=True, framealpha=0.95, edgecolor="#CBD5E0", borderpad=0.42)

    # --- Panel (b): Direct Bar-Resolution H^2 Hecke Traces vs Non-Base-Change Elliptic Curves ---
    zi_17 = next(r for r in data["zi_manifolds"] if r["level_label"] == "4+i")["direct_h2_hecke"]
    o7_11 = next(r for r in data["o7_manifolds"] if r["level_label"] == "1+2*tau_7")["direct_h2_hecke"]

    prime_labels = [
        r"$-1{+}2i$", r"$-1{-}2i$", r"$-3$", r"$3{+}2i$", r"$3{-}2i$", r"$-1{-}4i$",
        r"$1{-}2\tau$", r"$3$", r"$3{-}2\tau$", r"$3{+}2\tau$", r"$5{-}2\tau$",
        r"$3{-}4\tau$", r"$-1{+}4\tau$", r"$1{+}4\tau$", r"$5{-}4\tau$",
    ]
    x_zi = np.arange(6)
    y_zi_hecke = [int(next(iter(h["cuspidal_eigs"].keys()))) for h in zi_17]
    y_zi_ec = [int(h["ec_trace_E_4pi"]) for h in zi_17]
    assert y_zi_hecke == y_zi_ec

    x_o7 = np.arange(6, 15)
    y_o7_f1_ec = [int(h["ec_trace_f1_dim4"]) for h in o7_11]
    y_o7_f2_ec = [int(h["ec_trace_f2_dim2"]) for h in o7_11]
    y_o7_f1_hecke, y_o7_f2_hecke = [], []
    for h in o7_11:
        ce = {int(k): int(v) for k, v in h["cuspidal_eigs"].items()}
        if len(ce) == 1:
            eig = next(iter(ce.keys()))
            assert ce[eig] == 6
            y_o7_f1_hecke.append(eig)
            y_o7_f2_hecke.append(eig)
        else:
            e4 = next(k for k, v in ce.items() if v == 4)
            e2 = next(k for k, v in ce.items() if v == 2)
            y_o7_f1_hecke.append(e4)
            y_o7_f2_hecke.append(e2)
    assert y_o7_f1_hecke == y_o7_f1_ec and y_o7_f2_hecke == y_o7_f2_ec

    # Subtle shaded bands marking conjugate prime pairs with non-base-change asymmetry a_pi != a_{bar pi}
    for (x1, x2) in [(0, 1), (3, 4), (11, 12), (13, 14)]:
        ax2.axvspan(x1 - 0.36, x2 + 0.36, color="#FDE68A", alpha=0.35, zorder=0)

    ax2.axhline(0, color=C_SLATE, linewidth=0.8, alpha=0.55)
    ax2.axvline(5.5, color=C_SLATE, linestyle="--", linewidth=0.95, alpha=0.65)

    # Plot direct H^2 Hecke eigenvalues (filled markers) + elliptic curve traces (hollow larger rings)
    ax2.plot(x_zi, y_zi_hecke, "-o", color=C_BLUE, linewidth=1.4, markersize=5.1, zorder=3)
    ax2.scatter(x_zi, y_zi_ec, facecolors="none", edgecolors=C_NAVY, s=82, linewidths=1.1, zorder=5)

    ax2.plot(x_o7, y_o7_f1_hecke, "-s", color=C_TEAL, linewidth=1.4, markersize=4.9, zorder=3)
    ax2.scatter(x_o7, y_o7_f1_ec, facecolors="none", edgecolors=C_NAVY, s=82, linewidths=1.1, zorder=5)

    ax2.plot(x_o7, y_o7_f2_hecke, "-^", color=C_CRIMSON, linewidth=1.4, markersize=5.3, zorder=3)
    ax2.scatter(x_o7, y_o7_f2_ec, facecolors="none", edgecolors=C_NAVY, s=82, linewidths=1.1, zorder=5)

    ax2.text(2.5, 10.9, r"$\mathbb{Z}[i]$: $\Gamma(2){\cap}\Gamma_0(4{+}i)$", ha="center", va="center", fontsize=8.0, color=C_BLUE, fontweight="bold")
    ax2.text(10.0, 10.9, r"$\mathcal{O}_{-7}$: $\Gamma(2){\cap}\Gamma_0(1{+}2\tau_7)$", ha="center", va="center", fontsize=8.0, color=C_TEAL, fontweight="bold")

    legend_handles_b = [
        Line2D([0], [0], color=C_BLUE, marker="o", lw=1.4, ms=4.8, label=r"$E_{4+i}/\mathbb{Q}(i)$ (dim 4, 6/6)"),
        Line2D([0], [0], color=C_TEAL, marker="s", lw=1.4, ms=4.6, label=r"$E^{(1)}_{1+2\tau_7}$ (dim 4, 9/9)"),
        Line2D([0], [0], color=C_CRIMSON, marker="^", lw=1.4, ms=5.0, label=r"$E^{(2)}_{1+2\tau_7}$ (dim 2, 9/9)"),
        Line2D([0], [0], color="none", marker="o", mfc="none", mec=C_NAVY, mew=1.1, ms=6.8, label=r"Exact EC trace $a_{\mathfrak{p}}(E)$"),
        Patch(facecolor="#FDE68A", edgecolor="none", alpha=0.55, label=r"Asymmetry $a_\pi \neq a_{\bar\pi}$"),
    ]

    ax2.set_xticks(np.arange(15))
    ax2.set_xticklabels(prime_labels, rotation=42, ha="right", fontsize=7.3)
    ax2.set_ylim(-11.4, 12.0)
    ax2.set_ylabel(r"Exact $H^2_{\mathrm{cusp}}$ Hecke eigenvalue $a_{\mathfrak{p}}$")
    ax2.set_title(r"(b) Direct Bar-Resolution $H^2$ Hecke vs. Non-Base-Change Curves", fontweight="bold", pad=10)
    ax2.grid(True, linestyle=":", linewidth=0.55, alpha=0.6)
    ax2.legend(handles=legend_handles_b, loc="upper left", bbox_to_anchor=(0.01, 0.90), frameon=True, framealpha=0.95, edgecolor="#CBD5E0", borderpad=0.35, fontsize=6.9, handlelength=1.6, labelspacing=0.32)

    fig.tight_layout(pad=1.2)
    pdf_out = FIG_DIR / "fig6_bianchi_sczech_cup_products.pdf"
    png_out = FIG_DIR / "fig6_bianchi_sczech_cup_products.png"
    fig.savefig(pdf_out, bbox_inches="tight")
    fig.savefig(png_out, dpi=220, bbox_inches="tight")
    plt.close(fig)
    print(f"Wrote {pdf_out} and {png_out}")


if __name__ == "__main__":
    make_fig6_bianchi_cup_products()
