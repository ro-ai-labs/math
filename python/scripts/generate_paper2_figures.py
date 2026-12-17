#!/usr/bin/env python3
"""
Generate publication-quality vector figures (PDF + PNG previews) for Paper 2:
  "Holomorphic Elliptic-Unit Reciprocity Symbols and Modular Rigidity"

Outputs in preprints/automorphic-cohomology/02-holomorphic-elliptic-reciprocity/figures/:
  - fig1_residue_jumps.pdf (+ .png)
  - fig2_jplus_height_spectrum.pdf (+ .png)
  - fig3_kitaev_fourier_scaling.pdf (+ .png)
  - fig4_bianchi_knot_linking.pdf (+ .png)

Every plotted curve and data point comes directly from proved closed forms
and verified JSON artifacts in python/results/.
"""

from __future__ import annotations

import json
import math
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patches as patches
import numpy as np

PKG_DIR = Path(__file__).resolve().parent.parent
REPO_ROOT = PKG_DIR.parent
RES_DIR = PKG_DIR / "results"
FIG_DIR = REPO_ROOT / "preprints" / "automorphic-cohomology" / "02-holomorphic-elliptic-reciprocity" / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)

# Publication style (AMS / math.NT aesthetic)
plt.rcParams.update({
    "font.family": "serif",
    "font.serif": ["DejaVu Serif", "Computer Modern Roman", "Times New Roman"],
    "mathtext.fontset": "cm",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.5,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "legend.fontsize": 8.0,
    "axes.linewidth": 0.8,
    "lines.linewidth": 1.6,
    "lines.markersize": 5.2,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
})

# Colorblind-safe palette (Okabe-Ito inspired)
C_NAVY = "#1A365D"
C_BLUE = "#005A9C"
C_ORANGE = "#D95F02"
C_TEAL = "#1B9E77"
C_PURPLE = "#7570B3"
C_CRIMSON = "#C02942"
C_SLATE = "#4A5568"
C_GOLD = "#C88A00"


def make_fig1_residue_jumps() -> None:
    """Figure 1: 5-annulus torus decomposition + exact N >= 7 residue-jump resonances."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.4, 3.85), gridspec_kw={"width_ratios": [1.05, 1.15]})

    # --- Panel (a): 5-Annulus Torus Decomposition at U = tau / N (illustrated for N = 9) ---
    N_ex = 9
    u = 1.0 / N_ex
    bounds = [0.0, u, 2 * u, 0.5 - u, 1.0 - u, 1.0]
    colors = ["#E8EEF5", "#FDE6D2", "#D5F0E6", "#ECEBF5", "#E8EEF5"]
    labels = [
        r"$A_1$: $\ell_1 = u$" + "\n" + r"$c_1 = O(W)$",
        r"$A_2$: $\ell_2 = u$" + "\n" + r"$c_2 = -2W^{-1}-2$",
        r"$A_3$: $\ell_3 = \frac{1}{2}-3u$" + "\n" + r"$c_3 = W^{-2}+\delta_7 W^{-1}+3\delta_7+\delta_8$",
        r"$A_4$: $\ell_4 = \frac{1}{2}$" + "\n" + r"$c_4 = O(W^2)$",
        r"$A_5$: $\ell_5 = u$" + "\n" + r"$c_5 = c_1$",
    ]
    for i in range(5):
        rect = patches.Rectangle((bounds[i], 0.18), bounds[i + 1] - bounds[i], 0.50,
                                 facecolor=colors[i], edgecolor=C_SLATE, linewidth=0.9)
        ax1.add_patch(rect)
        mid = 0.5 * (bounds[i] + bounds[i + 1])
        if i == 2:
            ax1.text(mid, 0.43, r"$A_3$" + "\n" + r"$\ell_3=\frac{1}{2}-3u$", ha="center", va="center", fontsize=8.0, color="#0B5345", fontweight="bold")
        elif i == 3:
            ax1.text(mid, 0.43, r"$A_4$ ($\ell_4=\frac{1}{2}$)" + "\n" + r"$c_4 = O(W^2)$", ha="center", va="center", fontsize=8.3, color="#3B356B", fontweight="bold")
        else:
            ax1.text(mid, 0.43, f"$A_{i+1}$\n" + r"$\ell=u$", ha="center", va="center", fontsize=7.6, color="#2D3748")

    # Pole lines and residue jump annotations
    pole_x = [u, 2 * u, 0.5 - u, 1.0 - u]
    pole_lbl = [r"$r=u$" + "\n" + r"$(U)$", r"$r=2u$" + "\n" + r"$(2U)$",
                r"$r=\frac{1}{2}-u$" + "\n" + r"$(T_{2,3}-U)$", r"$r=1-u$" + "\n" + r"$(T_1-U)$"]
    for px, pl in zip(pole_x, pole_lbl):
        ax1.plot([px, px], [0.16, 0.72], color=C_CRIMSON, linestyle="--", linewidth=1.15)
        ax1.text(px, 0.12, pl, ha="center", va="top", fontsize=7.2, color=C_CRIMSON)

    # Jump callouts above the bar
    ax1.annotate(r"$J_1 = -\frac{2}{F(W^2)} \sim 2W^{-1}$", xy=(u, 0.71), xytext=(0.14, 0.90),
                 ha="center", fontsize=7.6, color=C_ORANGE,
                 arrowprops=dict(arrowstyle="->", color=C_ORANGE, lw=1.0))
    ax1.annotate(r"$J_2 = \frac{1}{F(W^3)} \sim -W^{-2}-(2+\delta_7)W^{-1}$", xy=(2 * u, 0.71), xytext=(0.45, 0.80),
                 ha="center", fontsize=7.6, color=C_TEAL,
                 arrowprops=dict(arrowstyle="->", color=C_TEAL, lw=1.0))
    ax1.annotate(r"$J_4 = 2W+O(W^2)$", xy=(1.0 - u, 0.71), xytext=(0.82, 0.90),
                 ha="center", fontsize=7.6, color=C_BLUE,
                 arrowprops=dict(arrowstyle="->", color=C_BLUE, lw=1.0))

    # Dominant c3 box
    ax1.text(0.50, -0.15,
             r"Periodicity $c_1=c_5$ + residue jumps $\Rightarrow\; c_3 = W^{-2} + \delta_7 W^{-1} + (3\delta_7 + \delta_8) + O(W)$",
             ha="center", va="top", fontsize=7.7, color="#1A202C",
             bbox=dict(boxstyle="round,pad=0.28", facecolor="#F7FAFC", edgecolor="#CBD5E0", lw=0.7))

    ax1.set_xlim(-0.03, 1.03)
    ax1.set_ylim(-0.26, 1.02)
    ax1.set_yticks([])
    ax1.set_xticks([0.0, 0.5, 1.0])
    ax1.set_xticklabels([r"$0$", r"$\frac{1}{2}$", r"$1$"])
    ax1.set_xlabel(r"Vertical torus coordinate $r = \log_{|q|}|V| \in (0, 1)$ (shown at $N = 9$)", labelpad=14)
    ax1.set_title(r"(a) Five-Annulus Residue-Jump Decomposition", pad=8)
    for spine in ["top", "right", "left"]:
        ax1.spines[spine].set_visible(False)

    # --- Panel (b): Normalized 3-term coefficients vs N = 7..24 ---
    Ns = np.arange(7, 25)
    AN = 0.5 - 3.0 / Ns
    d7 = (Ns == 7).astype(float)
    d8 = (Ns == 8).astype(float)

    coeff_m2 = -AN
    coeff_m1 = 2.0 / Ns - AN * d7
    coeff_0 = 1.0 + 2.0 / Ns - AN * (3.0 * d7 + d8)

    Ns_smooth = np.linspace(7.0, 24.0, 200)
    ax2.plot(Ns_smooth, -(0.5 - 3.0 / Ns_smooth), color=C_BLUE, linestyle=":", alpha=0.65, lw=1.1)
    ax2.plot(Ns_smooth, 2.0 / Ns_smooth, color=C_ORANGE, linestyle=":", alpha=0.65, lw=1.1)
    ax2.plot(Ns_smooth, 1.0 + 2.0 / Ns_smooth, color=C_TEAL, linestyle=":", alpha=0.65, lw=1.1)

    ax2.plot(Ns, coeff_0, "o-", color=C_TEAL, label=r"$[q^0]\,D / (c(c+1))$ (const.)")
    ax2.plot(Ns, coeff_m1, "s-", color=C_ORANGE, label=r"$[q^{-1/N}]\,D / (c(c+1))$")
    ax2.plot(Ns, coeff_m2, "^-", color=C_BLUE, label=r"$[q^{-2/N}]\,D / (c(c+1))$")

    # Highlight resonances at N=7 and N=8
    ax2.scatter([7, 7, 8], [coeff_0[0], coeff_m1[0], coeff_0[1]],
                s=95, facecolors="none", edgecolors=C_CRIMSON, linewidths=1.7, zorder=6)
    ax2.annotate(r"$\delta_7$ resonance ($-3A_7$)", xy=(7, coeff_0[0]), xytext=(10.2, 0.90),
                 fontsize=7.8, color=C_CRIMSON,
                 arrowprops=dict(arrowstyle="->", color=C_CRIMSON, lw=1.0))
    ax2.annotate(r"$\delta_8$ resonance ($-A_8$)", xy=(8, coeff_0[1]), xytext=(11.5, 1.33),
                 fontsize=7.8, color=C_CRIMSON,
                 arrowprops=dict(arrowstyle="->", color=C_CRIMSON, lw=1.0))
    ax2.annotate(r"$\delta_7$ shift ($-A_7$)", xy=(7, coeff_m1[0]), xytext=(10.0, 0.42),
                 fontsize=7.8, color=C_CRIMSON,
                 arrowprops=dict(arrowstyle="->", color=C_CRIMSON, lw=1.0))

    ax2.axhline(0.0, color="#A0AEC0", lw=0.7, linestyle="-")
    ax2.set_xlim(6.4, 24.6)
    ax2.set_ylim(-0.52, 1.48)
    ax2.set_xticks([7, 8, 10, 12, 14, 16, 18, 20, 22, 24])
    ax2.set_xlabel(r"Torsion level $N \geq 7$ ($c = \mathrm{lcm}(2, N) - 1,\; a = 2c + 1$)")
    ax2.set_ylabel(r"Normalized Laurent coefficient $D / (c(c+1))$")
    ax2.set_title(r"(b) Exact Three-Term Cusp Coefficients ($7 \leq N \leq 24$)", pad=8)
    ax2.grid(True, linestyle=":", alpha=0.4)
    ax2.legend(loc="center right", frameon=True, framealpha=0.92, edgecolor="#CBD5E0")

    plt.tight_layout()
    fig.savefig(FIG_DIR / "fig1_residue_jumps.pdf", bbox_inches="tight")
    fig.savefig(FIG_DIR / "fig1_residue_jumps.png", dpi=220, bbox_inches="tight")
    plt.close(fig)
    print("Wrote fig1_residue_jumps.pdf / .png")


def make_fig2_jplus_height_spectrum() -> None:
    """Figure 2: Height collapse (M_k vs J_+ vs K_{-4}) + Prime & Composite Extremality."""
    mk_data = json.load(open(RES_DIR / "mk_height_spectrum_results.json"))["curves"]
    audit = json.load(open(RES_DIR / "frontier_paper2_proofs_audit.json"))["audit_1a_1c_integrality_extremality"]

    # Verified Table 1 data for E_7(F_p)
    e7_rows = [
        (43, 31, 0.26414, 1.0000),
        (67, 79, 0.32323, 1.1266),
        (163, 139, 0.28241, 1.3022),
        (211, 199, 0.30008, 1.4302),
        (823, 829, 0.29783, 1.8198),
        (2143, 2089, 0.28248, 1.9780),
        (8467, 8563, 0.29181, 2.3335),
        (32503, 32839, 0.28891, 2.6487),
        (65167, 64879, 0.28916, 2.8210),
    ]
    e7_p = np.array([r[0] for r in e7_rows], dtype=float)
    e7_n = np.array([r[1] for r in e7_rows], dtype=float)
    e7_max_over_sqrtp = np.array([r[2] for r in e7_rows], dtype=float)
    e7_max = e7_max_over_sqrtp * np.sqrt(e7_p)
    e7_rms = np.array([r[3] for r in e7_rows], dtype=float)

    mk_n = np.array([r["n"] for r in mk_data], dtype=float)
    mk_rms = np.array([r.get("rms_Mk", r.get("rms")) for r in mk_data], dtype=float)

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.4, 3.85))

    # --- Panel (a): Log-log height collapse ---
    n_grid = np.logspace(np.log10(25), np.log10(80000), 200)
    ax1.loglog(n_grid, 0.53262 * np.sqrt(n_grid) * np.log(n_grid), "--", color=C_CRIMSON, alpha=0.65, lw=1.2,
               label=r"$0.5326\sqrt{n}\ln n$ (Chowla–Selberg)")
    ax1.loglog(mk_n, mk_rms, "o", color=C_CRIMSON, label=r"$\mathrm{RMS}(|M_k|)$ (mod-$p^2$)")

    ax1.loglog(n_grid, np.sqrt(n_grid) / (2 * math.sqrt(3)), ":", color=C_BLUE, alpha=0.75, lw=1.2,
               label=r"$\sqrt{n}/(2\sqrt{3})$ ($|\mathcal{J}_{-3}(2,\alpha)|$)")
    ax1.loglog(e7_n, e7_max, "s", color=C_BLUE, label=r"$\max_k |\mathcal{J}_+(k,\alpha)|$ (mod-$p^1$)")

    ax1.loglog(n_grid, 0.255 * np.log(n_grid), "-.", color=C_TEAL, alpha=0.75, lw=1.2,
               label=r"$0.255\ln n$ fit")
    ax1.loglog(e7_n, e7_rms, "^", color=C_TEAL, label=r"$\mathrm{RMS}(|\mathcal{J}_+(k,\alpha)|)$")

    ax1.set_xlim(22, 95000)
    ax1.set_ylim(0.65, 18000)
    ax1.set_xlabel(r"Torsion group order $n = N(\alpha)$")
    ax1.set_ylabel(r"Symbol height (log scale)")
    ax1.set_title(r"(a) Logarithmic Height Collapse: $M_k$ vs. $\mathcal{J}_+(k,\alpha)$", pad=8)
    ax1.grid(True, which="both", linestyle=":", alpha=0.35)
    ax1.legend(loc="upper left", frameon=True, framealpha=0.95, edgecolor="#CBD5E0", fontsize=7.2)

    # --- Panel (b): Prime & Composite Extremality vs 1/(2 sqrt(3)) envelope ---
    asym = 1.0 / (2.0 * math.sqrt(3.0))
    N_grid = np.logspace(np.log10(20), np.log10(80000), 200)
    upper_env = (1.0 + 1.0 / np.sqrt(N_grid)) / (2.0 * math.sqrt(3.0))
    lower_env = (1.0 - 1.0 / np.sqrt(N_grid)) / (2.0 * math.sqrt(3.0))
    ax2.fill_between(N_grid, lower_env, upper_env, color=C_BLUE, alpha=0.10,
                     label=r"$\frac{1 \pm N(c)^{-1/2}}{2\sqrt{3}}$ closed-form band")
    ax2.axhline(asym, color=C_SLATE, linestyle="--", lw=1.1, label=r"$\frac{1}{2\sqrt{3}} \approx 0.28868$")

    # Prime-order curves: normalize by sqrt(N(alpha)) = sqrt(n)
    # Note Table 1 reported max|J_+| / sqrt(p), so max|J_+| / sqrt(n) = (max|J_+| / sqrt(p)) * sqrt(p / n)
    e7_max_over_sqrtn = e7_max_over_sqrtp * np.sqrt(e7_p / e7_n)
    ax2.semilogx(e7_n, e7_max_over_sqrtn, "o", color=C_BLUE, markersize=5.8,
                 label=r"Prime $\alpha = \pi_p - 1$ (9 curves, $n \leq 64,879$)")

    # Composite / skewed Eisenstein moduli from audit
    comp_N = np.array([row["N_c"] for row in audit if not row["is_prime_N"]], dtype=float)
    comp_val = np.array([row["max_abs_J_plus"] / math.sqrt(row["N_c"]) for row in audit if not row["is_prime_N"]], dtype=float)
    prime_aud_N = np.array([row["N_c"] for row in audit if row["is_prime_N"]], dtype=float)
    prime_aud_val = np.array([row["max_abs_J_plus"] / math.sqrt(row["N_c"]) for row in audit if row["is_prime_N"]], dtype=float)

    ax2.semilogx(comp_N, comp_val, "D", color=C_ORANGE, markersize=5.6,
                 label=r"Composite/rational $c$ ($5,7,25,35,\pi_7^2,\pi_7\pi_{13},5\pi_7,19+\omega$)")
    if len(prime_aud_N):
        ax2.semilogx(prime_aud_N, prime_aud_val, "o", color=C_BLUE, markersize=5.8)

    ax2.text(0.97, 0.06,
             r"Every prime & composite modulus:" + "\n" + r"$\max|\mathcal{J}_+| / |\mathcal{J}_{-3}(2,c)| = 1.00000$" + "\n" + r"(0 violations across $111,810$ labels)",
             transform=ax2.transAxes, ha="right", va="bottom", fontsize=7.6, color="#1A202C",
             bbox=dict(boxstyle="round,pad=0.3", facecolor="#FFFDF5", edgecolor=C_GOLD, lw=0.8))

    ax2.set_xlim(18, 95000)
    ax2.set_ylim(0.215, 0.365)
    ax2.set_xlabel(r"Eisenstein norm $N(c)$")
    ax2.set_ylabel(r"$\max_{k}\,|\mathcal{J}_+(k,c)| / \sqrt{N(c)}$")
    ax2.set_title(r"(b) Extremality Envelope Across Prime & Composite Moduli", pad=8)
    ax2.grid(True, which="both", linestyle=":", alpha=0.35)
    ax2.legend(loc="upper right", frameon=True, framealpha=0.92, edgecolor="#CBD5E0", fontsize=7.2)

    plt.tight_layout()
    fig.savefig(FIG_DIR / "fig2_jplus_height_spectrum.pdf", bbox_inches="tight")
    fig.savefig(FIG_DIR / "fig2_jplus_height_spectrum.png", dpi=220, bbox_inches="tight")
    plt.close(fig)
    print("Wrote fig2_jplus_height_spectrum.pdf / .png")


def make_fig3_kitaev_fourier_scaling() -> None:
    """Figure 3: Proved Chowla-Selberg 12-peak convergence (Theorem 5.2) and DFT peak power scaling."""
    w3 = json.load(open(RES_DIR / "frontier_obj1_wave3_results.json"))["probe_3a_dft_scaling_65k"]
    w4 = json.load(open(RES_DIR / "frontier_obj1_wave4_results.json"))
    fk = json.load(open(RES_DIR / "frontier_fourier_kloosterman_audit.json"))

    amp_half = fk["constants"]["amp_half_2_over_sqrt3_s2"]
    amp_sixth = fk["constants"]["amp_sixth_1_over_s2"]
    fk_rows = fk["part2_chowla_selberg_12peaks"]

    fk_ns = np.array([r["n"] for r in fk_rows], dtype=float)
    r0_mags = np.array([r["dft_r0_over_n_mag"] for r in fk_rows], dtype=float)
    f1_mags = np.array([r["dft_f1_over_n_mag"] for r in fk_rows], dtype=float)
    psi_I_mags = np.array([r["psi_I_r0_mag"] for r in fk_rows], dtype=float)
    pow_R = np.array([r["pow_psi_R_r0"] for r in fk_rows], dtype=float)
    pow_raw = np.array([r["pow_raw_r0"] for r in fk_rows], dtype=float)

    # Collect E_7 empirical nonlinear observables from w3 (199..64879) + w4 (263083)
    e7_ns, log1p_pows, ge2_pows, zbit_pows = [], [], [], []
    for c in w3["curves"]:
        e7_ns.append(c["n"])
        log1p_pows.append(c["obs"]["log1p_mag"]["pub_pow"])
        ge2_pows.append(c["obs"]["ge2_bit"]["pub_pow"])
        zbit_pows.append(c["obs"]["zero_bit"]["pub_pow"])
    c263 = w4["probe_4a_263k"]
    e7_ns.append(c263["n"])
    log1p_pows.append(c263["obs"]["log1p_mag"]["max_pow"])
    ge2_pows.append(c263["obs"]["ge2_bit"]["max_pow"])
    zbit_pows.append(c263["obs"]["zero_bit"]["max_pow"])

    e7_ns = np.array(e7_ns, dtype=float)
    log1p_pows = np.array(log1p_pows, dtype=float)
    ge2_pows = np.array(ge2_pows, dtype=float)
    zbit_pows = np.array(zbit_pows, dtype=float)

    e4_rows = w4["probe_4b_e4_universality"]
    e4_ns = np.array([r["n"] for r in e4_rows], dtype=float)
    e4_signed = np.array([r["signed_K_max_pow"] for r in e4_rows], dtype=float)

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.6, 3.95))

    # --- Panel (a): Proved Chowla-Selberg Fourier limits (Theorem 5.2) ---
    ax1.axhline(amp_half, color=C_NAVY, linestyle="--", lw=1.2, alpha=0.85,
                label=r"Proved $\frac{2}{\sqrt{3}|s|^2} = 0.19577$")
    ax1.axhline(amp_sixth, color=C_TEAL, linestyle="-.", lw=1.1, alpha=0.85,
                label=r"Proved $\frac{1}{|s|^2} = 0.16954$")
    ax1.axhline(0.0, color="#A0AEC0", linestyle=":", lw=0.9)

    ax1.semilogx(fk_ns, r0_mags, "o-", color=C_BLUE, markersize=4.8,
                 label=r"$|\widehat{\mathcal{J}_+}(r_0)|/n$ ($r_0 = 2^{-1}b$)")
    ax1.semilogx(fk_ns, f1_mags, "s-", color=C_TEAL, markersize=4.3,
                 label=r"$|\widehat{\mathcal{J}_+}(f_1)|/n$ ($f_1 = \frac{a-2b}{6}$)")
    ax1.semilogx(fk_ns, psi_I_mags, "v:", color=C_CRIMSON, markersize=4.2,
                 label=r"$|\widehat{\operatorname{Im}}(\delta_\alpha^{-1}\mathcal{J}_+)(r_0)|/n \to 0$")

    ax1.text(0.98, 0.31,
             r"$n = 263{,}083$:" + "\n"
             r"$|\widehat{\mathcal{J}_+}(r_0)|/n = 0.19841$ ($-0.75^\circ$)" + "\n"
             r"$|\widehat{\mathcal{J}_+}(f_1)|/n = 0.16949$" + "\n"
             r"Real proj. err $= 7.5\times 10^{-4}$",
             transform=ax1.transAxes, ha="right", va="center", fontsize=7.1, color="#1A202C",
             bbox=dict(boxstyle="round,pad=0.3", facecolor="#F7FAFC", edgecolor=C_BLUE, lw=0.8))

    ax1.set_xlim(22, 420000)
    ax1.set_ylim(-0.012, 0.285)
    ax1.set_xlabel(r"Prime group order $n$")
    ax1.set_ylabel(r"Normalized $1$D DFT amplitude $|\widehat{\psi}(r)|/n$")
    ax1.set_title("(a) Proved Chowla\u2013Selberg Fourier Limits (Theorem 5.2)", pad=8)
    ax1.grid(True, which="both", linestyle=":", alpha=0.35)
    ax1.legend(loc="upper right", ncol=2, frameon=True, framealpha=0.95, edgecolor="#CBD5E0", fontsize=6.4, columnspacing=0.8)

    # --- Panel (b): Normalized DFT peak power & unconditional Kitaev trials ---
    mask_199 = fk_ns >= 199
    n_grid = np.logspace(np.log10(150), np.log10(380000), 200)
    ax2.loglog(n_grid, 1.20 * n_grid / (np.log(n_grid) ** 2), "--", color=C_SLATE, lw=1.1, alpha=0.75,
               label=r"$1.20\, n / \ln^2 n$ reference")
    ax2.loglog(fk_ns[mask_199], pow_R[mask_199], "o-", color=C_NAVY, lw=1.7, markersize=4.8,
               label=r"$E_7$ proved $\operatorname{Re}(\delta_\alpha^{-1}\mathcal{J}_+)$ at $r_0$")
    ax2.loglog(e7_ns, log1p_pows, "s-", color=C_BLUE, markersize=4.2,
               label=r"$E_7$ $\log(1+|\mathcal{J}_+|)$ at $f_1$")
    ax2.loglog(fk_ns[mask_199], pow_raw[mask_199], "^-", color=C_ORANGE, markersize=4.4,
               label=r"$E_7$ proved raw complex $\mathcal{J}_+$ at $r_0$")
    ax2.loglog(e7_ns[1:], ge2_pows[1:], "D:", color=C_TEAL, markersize=3.8,
               label=r"$E_7$ $1$-bit $\mathbf{1}[|\mathcal{J}_+|\geq 2]$")
    ax2.loglog(e4_ns, e4_signed, "P-.", color=C_PURPLE, markersize=4.5,
               label=r"$E_{-4}$ signed $\mathcal{K}_{-4}$")

    ax2.text(0.97, 0.06,
             "Unconditional blind Kitaev (proved $r_0$, phase):\n"
             r"20/20 raw $\mathcal{J}_+$ & 20/20 $\operatorname{Re}(\delta_\alpha^{-1}\mathcal{J}_+)$" + "\n"
             r"at $n \in \{8{,}563;\; 64{,}879;\; 263{,}083\}$ (120/120)",
             transform=ax2.transAxes, ha="right", va="bottom", fontsize=7.0, color="#1A202C",
             bbox=dict(boxstyle="round,pad=0.3", facecolor="#F0FFF4", edgecolor=C_TEAL, lw=0.8))

    ax2.set_xlim(140, 420000)
    ax2.set_ylim(4.0, 3400)
    ax2.set_xlabel(r"Prime group order $n$")
    ax2.set_ylabel(r"Normalized $1$D DFT peak power $\mathrm{Pow}$")
    ax2.set_title(r"(b) DFT Peak Power & Unconditional Kitaev Recovery", pad=8)
    ax2.grid(True, which="both", linestyle=":", alpha=0.35)
    ax2.legend(loc="upper left", frameon=True, framealpha=0.93, edgecolor="#CBD5E0", fontsize=6.7)

    plt.tight_layout()
    fig.savefig(FIG_DIR / "fig3_kitaev_fourier_scaling.pdf", bbox_inches="tight")
    fig.savefig(FIG_DIR / "fig3_kitaev_fourier_scaling.png", dpi=220, bbox_inches="tight")
    plt.close(fig)
    print("Wrote fig3_kitaev_fourier_scaling.pdf / .png")


def make_fig4_bianchi_knot_linking() -> None:
    """Figure 4: O(log ||gamma||) hyperbolic knot/link linking numbers + Gaussian K_+ extremality."""
    audit_path = RES_DIR / "bianchi_homomorphisms_and_knots_audit.json"
    with open(audit_path, "r", encoding="utf-8") as f:
        data = json.load(f)

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.4, 3.85))

    # --- Panel (a): O(log ||gamma||) Scaling of Hyperbolic Linking-Number Algorithms ---
    sc = data["hyperbolic_links_verification"]["scaling"]
    sch_e = data["eisenstein_schreier_certificate"]
    sch_g = data["gaussian_schreier_certificate"]
    cr = data["cusp_boundary_ranks"]
    oos = data["hyperbolic_links_verification"]["out_of_sample_exact"]
    total_oos = sum(int(v.split("/")[0]) for v in oos.values())
    total_oos_den = sum(int(v.split("/")[1]) for v in oos.values())
    series = [
        ("figure_eight", r"Figure-Eight Knot $4_1$ (4-term $\mathcal{J}_{-3}$, incl. gcd)", C_NAVY, "o-"),
        ("borromean_rings", r"Borromean Rings $6_2^3$ (2-term $M_3$-sym. $\mathcal{K}_{-4}$)", C_TEAL, "s-"),
        ("whitehead_link", r"Whitehead Link $5_1^2$ (2-term pure $\mathcal{K}_{-4}$)", C_ORANGE, "^-"),
    ]
    max_x = 0.0
    max_y = 0.0
    for key, lbl, col, fmt in series:
        rows = sc[key]
        pow_bits = np.array([r["pow_bits"] for r in rows], dtype=float)
        divs = np.array([r["euc_divisions"] for r in rows], dtype=float)
        order_idx = np.argsort(pow_bits)
        ax1.plot(pow_bits[order_idx], divs[order_idx], fmt, color=col, markersize=5.0, label=lbl)
        max_x = max(max_x, float(pow_bits.max()))
        max_y = max(max_y, float(divs.max()))

    # Also show Figure-Eight core descent divisions (excluding upfront gcd guard) as a dashed trace
    f8_rows = sc["figure_eight"]
    f8_bits = np.array([r["pow_bits"] for r in f8_rows], dtype=float)
    f8_core = np.array([r["core_divisions"] for r in f8_rows], dtype=float)
    f8_ord = np.argsort(f8_bits)
    ax1.plot(f8_bits[f8_ord], f8_core[f8_ord], "o--", color=C_BLUE, markersize=3.8, lw=1.15, alpha=0.85,
             label=r"Figure-Eight $4_1$ (core descent divs only)")

    # Reference linear slope proportional to coefficient bit-length 1 + floor(log_2 H)
    x_ref = np.linspace(20.0, 1550.0, 100)
    ax1.plot(x_ref, 4.65 * x_ref, ":", color=C_SLATE, linewidth=1.1, alpha=0.7,
             label=r"Linear reference $\propto 1 + \lfloor\log_2 H(\gamma^m)\rfloor$")

    ax1.text(0.98, 0.04,
             "Schreier certificates (0 fails):\n"
             rf"$\Gamma(2\theta)$: {sch_e['fig8_conjugation_pairs']:,} pairs ($4_1$, {cr['eisenstein_j_at_2_1_rank']}/{cr['eisenstein_cusps']} cusps)" + "\n"
             rf"$\Gamma(2(1+i))$: {sch_g['borromean_conjugation_pairs']:,} ($6_2^3$), {sch_g['whitehead_conjugation_pairs']:,} ($5_1^2$)" + "\n"
             rf"Cusps: {cr['gaussian_full_w_i1_rank']}/{cr['gaussian_cusps']} full $W$, {cr['gaussian_k4_at_1_1_rank']}/{cr['gaussian_cusps']} odd $\mathcal{{K}}$; {total_oos}/{total_oos_den} words",
             transform=ax1.transAxes, ha="right", va="bottom", fontsize=6.5, color="#1A202C",
             bbox=dict(boxstyle="round,pad=0.28", facecolor="#F0F7FF", edgecolor=C_BLUE, lw=0.8))

    ax1.set_ylim(-400, max(12200, int(max_y * 1.18)))
    ax1.set_xlim(-50, max(2060, int(max_x * 1.07)))

    ax1.set_xlabel(r"Coefficient bit-length $1 + \lfloor\log_2 H(\gamma^m)\rfloor$ (word lengths $16$–$512$)")
    ax1.set_ylabel(r"Total nearest-quotient divisions")
    ax1.set_title(r"(a) $O(\log\|\gamma\|)$ Hyperbolic Link Invariants", pad=8)
    ax1.grid(True, linestyle=":", alpha=0.4)
    ax1.legend(loc="upper left", frameon=True, framealpha=0.94, edgecolor="#CBD5E0", fontsize=6.5)

    # --- Panel (b): Gaussian K_+(k, c) Extremality Envelope ---
    k4 = data["k4_extremality_and_256bit"]
    pts = np.array(k4["envelope_points"], dtype=float)
    ns_c = pts[:, 0]
    ratios = pts[:, 3]
    env_exact = pts[:, 2] / np.sqrt(ns_c)

    ax2.axhline(0.5, color=C_CRIMSON, linestyle="--", linewidth=1.25,
                label=r"Strict ceiling $\frac{1}{2}$ ($|\mathcal{K}_+| < \frac{\sqrt{N(c)}}{2}$)")
    ax2.scatter(ns_c, env_exact, s=26, facecolors="none", edgecolors=C_ORANGE, linewidths=0.85,
                alpha=0.85, label=r"Closed-form $M(c)/\sqrt{N(c)}$")
    ax2.scatter(ns_c, ratios, s=11, color=C_NAVY, alpha=0.82,
                label=rf"Observed $\max_k |\mathcal{{K}}_+|/\sqrt{{N(c)}}$ ({k4['exact_envelope_matches']}/{k4['primary_moduli_count']})")

    ax2.text(0.98, 0.04,
             "Gaussian pure-integer cocycle:\n"
             rf"$\mathcal{{K}}_{{-4}}\in\mathbb{{Z}}$ via Schreier ({sch_g['k4_integrality_schreier_pairs']}+{sch_g['k4_integrality_odd_reps']})" + "\n"
             rf"{k4['total_coprime_pairs']:,} pairs: {k4['bound_violations']} violations" + "\n"
             rf"256-bit recip.: {k4['reciprocity_256bit_pairs']} (avg {k4['reciprocity_256bit_avg_steps']:.1f} divs)",
             transform=ax2.transAxes, ha="right", va="bottom", fontsize=7.2, color="#1A202C",
             bbox=dict(boxstyle="round,pad=0.30", facecolor="#FFFBEB", edgecolor=C_GOLD, lw=0.8))

    ax2.set_xlim(0, 515)
    ax2.set_ylim(0.08, 0.545)
    ax2.set_xlabel(r"Primary Gaussian modulus norm $N(c)$ ($c \equiv 1\ (\mathrm{mod}\ 2(1+i))$)")
    ax2.set_ylabel(r"Normalized maximum $\max_k |\mathcal{K}_+(k, c)| / \sqrt{N(c)}$")
    ax2.set_title(r"(b) Gaussian $\mathcal{K}_+(k, c)$ Extremality Envelope ($N(c) \leq 500$)", pad=8)
    ax2.grid(True, linestyle=":", alpha=0.4)
    ax2.legend(loc="lower left", frameon=True, framealpha=0.95,
               edgecolor="#CBD5E0", fontsize=6.9)

    plt.tight_layout()
    fig.savefig(FIG_DIR / "fig4_bianchi_knot_linking.pdf", bbox_inches="tight")
    fig.savefig(FIG_DIR / "fig4_bianchi_knot_linking.png", dpi=220, bbox_inches="tight")
    plt.close(fig)
    print("Wrote fig4_bianchi_knot_linking.pdf / .png")


if __name__ == "__main__":
    make_fig1_residue_jumps()
    make_fig2_jplus_height_spectrum()
    make_fig3_kitaev_fourier_scaling()
    make_fig4_bianchi_knot_linking()
    print("ALL_FIGURES_OK")
