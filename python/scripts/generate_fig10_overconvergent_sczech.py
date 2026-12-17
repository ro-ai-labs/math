"""Generate Figure 10 (publication vector PDF) for Paper 08:
Left panel:  Exact torsion-free Farey fundamental domains for Gamma_0(11) and Gamma_0(14)
             supporting Pollack-Stevens overconvergent lifting of Paper 07's Sczech cocycles.
Right panel: Exact collinear trace-zero geometry of the non-abelian D_12 Stark-Heegner point
             P_321 on E_11a1^(−3): 3*Y^2 = -4x^3 + 4x^2 + 40x + 79 intersected by the line
             Y = (7 - 8x)/3 at all three conjugate cubic roots of 3x^3 + 13x^2 - 58x - 47 = 0.
"""
from __future__ import annotations

import math
from pathlib import Path
import sys

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "preprints" / "explicit-class-field-theory" / "08-overconvergent-sczech-stark-heegner" / "figures" / "fig10_overconvergent_stark_heegner.pdf"


def draw_geodesic(ax, x1: float, x2: float, color: str, lw: float = 1.6, ls: str = "-", label: str | None = None) -> None:
    cx = 0.5 * (x1 + x2)
    r = 0.5 * abs(x2 - x1)
    th = np.linspace(0.0, math.pi, 300)
    ax.plot(cx + r * np.cos(th), r * np.sin(th), color=color, lw=lw, ls=ls, label=label)


def main() -> None:
    OUT.parent.mkdir(parents=True, exist_ok=True)
    plt.rcParams.update({
        "font.family": "serif",
        "font.size": 9.5,
        "axes.titlesize": 10.5,
        "axes.labelsize": 9.5,
        "legend.fontsize": 8.0,
    })

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.4))

    # --- Left Panel: Projectively Torsion-Free Farey Fundamental Domains of Gamma_0(11) & Gamma_0(14) ---
    # Gamma_0(11) Farey vertices: 0, 1/3, 1/2, 2/3, 1
    # Exact side pairings: e_1 = (0, 1/3) <-> e_3 = (1/2, 2/3) via gamma_1, and
    #                      e_2 = (1/3, 1/2) <-> e_4 = (2/3, 1) via gamma_2.
    ax1.axvline(0.0, color="#1f2937", lw=1.6, ls="-", label=r"$\Gamma_0(11)$ cusp sides ($T$)")
    ax1.axvline(1.0, color="#1f2937", lw=1.6, ls="-")
    draw_geodesic(ax1, 0.0, 1.0 / 3.0, "#1d4ed8", lw=2.0, label=r"$\Gamma_0(11)$ pair $e_1 \leftrightarrow e_3$ ($\gamma_1$)")
    draw_geodesic(ax1, 0.5, 2.0 / 3.0, "#1d4ed8", lw=2.0)
    draw_geodesic(ax1, 1.0 / 3.0, 0.5, "#059669", lw=2.0, label=r"$\Gamma_0(11)$ pair $e_2 \leftrightarrow e_4$ ($\gamma_2$)")
    draw_geodesic(ax1, 2.0 / 3.0, 1.0, "#059669", lw=2.0)

    # Shade fundamental domain of Gamma_0(11)
    xs_fill = np.linspace(0.0, 1.0, 800)
    ys_bot = np.zeros_like(xs_fill)
    arcs = [(0.0, 1 / 3), (1 / 3, 0.5), (0.5, 2 / 3), (2 / 3, 1.0)]
    for x0, x1 in arcs:
        cx, r = 0.5 * (x0 + x1), 0.5 * (x1 - x0)
        mask = (xs_fill >= x0) & (xs_fill <= x1)
        ys_bot[mask] = np.sqrt(np.maximum(0.0, r * r - (xs_fill[mask] - cx) ** 2))
    ax1.fill_between(xs_fill, ys_bot, 0.84, color="#dbeafe", alpha=0.45)

    # Overlay Gamma_0(14) Farey arcs in subtle dashed red/orange: 0, 1/4, 2/7, 1/3, 1/2, 2/3, 5/7, 3/4, 1
    v14 = [0.0, 1 / 4, 2 / 7, 1 / 3, 0.5, 2 / 3, 5 / 7, 3 / 4, 1.0]
    for i in range(len(v14) - 1):
        draw_geodesic(
            ax1, v14[i], v14[i + 1], "#dc2626", lw=1.1, ls="--",
            label=r"$\Gamma_0(14)$ Farey arcs ($R = 4$)" if i == 0 else None,
        )

    # Label key Farey cusps
    for xv, lbl in [(0.0, "0"), (1 / 3, "1/3"), (0.5, "1/2"), (2 / 3, "2/3"), (1.0, "1")]:
        ax1.plot(xv, 0.0, "ko", ms=3.5)
        ax1.text(xv, -0.045, lbl, ha="center", va="top", fontsize=8.5)

    ax1.text(0.5, 0.36, r"$\mathcal{F}(\Gamma_0(11))$ (free on $T, \gamma_1, \gamma_2$)" "\n"
             r"$U_{11}\Psi_{11}^{\mathrm{Scz}} = +\Psi_{11}^{\mathrm{Scz}}$ ($\mathbb{Z}_{11}$-integral)",
             ha="center", va="center", fontsize=8.1,
             bbox=dict(boxstyle="round,pad=0.32", fc="white", ec="#93c5fd", alpha=0.92))
    ax1.set_xlim(-0.08, 1.08)
    ax1.set_ylim(-0.10, 0.84)
    ax1.set_xlabel(r"$\operatorname{Re}(\tau)$")
    ax1.set_ylabel(r"$\operatorname{Im}(\tau)$")
    ax1.set_title(r"(a) Torsion-Free Farey Domains for Overconvergent Lifting")
    ax1.legend(loc="upper center", fontsize=7.6, framealpha=0.94)
    ax1.grid(True, alpha=0.22)

    # --- Right Panel: Exact Collinear Trace-Zero S_3 Stark-Heegner Point P_321 on E_11a1^(-3) ---
    # Curve E_11a1^(-3): 3*Y^2 = -4*x^3 + 4*x^2 + 40*x + 79  (where 2y + 1 = Y * sqrt(-3))
    # Line: Y = (7 - 8x)/3 intersects at roots of 3x^3 + 13x^2 - 58x - 47 = 0!
    rhs_fn = lambda x: (-4.0 * x**3 + 4.0 * x**2 + 40.0 * x + 79.0) / 3.0
    # Real root of -4x^3 + 4x^2 + 40x + 79 = 0 is around x_max ~ 4.3463
    x_roots_rhs = np.roots([-4.0, 4.0, 40.0, 79.0])
    x_max_real = float(max(r.real for r in x_roots_rhs if abs(r.imag) < 1e-9))

    xs_curve = np.linspace(-8.2, x_max_real, 2000)
    ys_sq = np.maximum(0.0, rhs_fn(xs_curve))
    ys_pos = np.sqrt(ys_sq)
    ax2.plot(xs_curve, ys_pos, color="#1e3a8a", lw=2.0, label=r"$E_{11a1}^{(-3)}:\; 3Y^2 = -4x^3+4x^2+40x+79$")
    ax2.plot(xs_curve, -ys_pos, color="#1e3a8a", lw=2.0)

    xs_line = np.linspace(-8.2, 4.8, 400)
    ys_line = (7.0 - 8.0 * xs_line) / 3.0
    ax2.plot(xs_line, ys_line, color="#dc2626", lw=1.6, ls="--", label=r"Collinear trace line $Y = (7 - 8x)/3$")

    # Exact three conjugate cubic roots of 3x^3 + 13x^2 - 58x - 47 = 0
    sh_roots = sorted(float(r.real) for r in np.roots([3.0, 13.0, -58.0, -47.0]))
    sh_ys = [(7.0 - 8.0 * xr) / 3.0 for xr in sh_roots]
    ax2.scatter(sh_roots, sh_ys, color="#f59e0b", edgecolor="#991b1b", s=62, zorder=5,
                label=r"Conjugates $P_1, P_2, P_3$ ($P_1+P_2+P_3 = O$)")

    offsets = [(0.35, 1.8), (0.35, 6.2), (-2.35, -3.2)]
    labels = [
        rf"$P_1\,(x\approx {sh_roots[0]:.2f})$",
        rf"$P_2\,(x\approx {sh_roots[1]:.2f})$",
        rf"$P_3\,(x\approx {sh_roots[2]:+.2f})$",
    ]
    for xr, yr, (dx, dy), lbl in zip(sh_roots, sh_ys, offsets, labels):
        ax2.annotate(lbl, xy=(xr, yr), xytext=(xr + dx, yr + dy),
                     fontsize=8.2, fontweight="bold", color="#7f1d1d",
                     arrowprops=dict(arrowstyle="->", color="#991b1b", lw=0.9))

    ax2.set_xlim(-8.3, 5.2)
    ax2.set_ylim(-25.0, 27.0)
    ax2.set_xlabel(r"$x$")
    ax2.set_ylabel(r"$Y = (2y + 1)/\sqrt{-3}$")
    ax2.set_title("(b) Collinear $D_{12}$ Stark–Heegner Point $P_{321}$ on $E_{11a1}$")
    ax2.legend(loc="lower right", fontsize=7.6, framealpha=0.94)
    ax2.grid(True, alpha=0.22)

    fig.tight_layout()
    fig.savefig(OUT, bbox_inches="tight")
    print(f"Generated {OUT}")


if __name__ == "__main__":
    main()
