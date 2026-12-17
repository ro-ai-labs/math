"""Generate Publication Vector Figure 8 for Paper 06 (fig8_higher_rank_sl3_shintani.pdf).

Left panel: Exponential convergence of Complex 2D Projective Shintani Telescoping
  log10 |S(R) * det(V_L) * Norm(y) - 1| vs R = 1..9 across generic and singular covectors.
Right panel: Log-modulus tropical fan Sigma_0 U Sigma_1 U Sigma_2 in R^2 for the rank-2
  norm-1 unit group U = <C, U_2> of the non-abelian S_3 field L_nonab over Q(omega),
  highlighting the unique contributing boundary transition Sigma_0 -> Sigma_1 and interior
  singular lattice hits (m_0 . u e_0 = 0).
"""
import json
import math
import os
from pathlib import Path
import sys

os.environ.setdefault("MPLCONFIGDIR", "/tmp/matplotlib_paper6")

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import mpmath as mp

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "python" / "src"))

from ecdlp_barriers.higher_rank_sczech import EllipticSL3Cocycle


def main() -> None:
    audit_path = ROOT / "python" / "results" / "higher_rank_sczech_audit.json"
    data = json.loads(audit_path.read_text(encoding="utf-8"))
    shint = data["shintani_telescoping"]

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.4), dpi=300)
    plt.rcParams.update({"font.family": "serif", "font.size": 9.5})

    # --- Left Panel: Exponential Shintani Convergence (Generic + Singular Covectors) ---
    styles = [
        ("generic_(1,0,0)", r"Generic $m_0=(1,0,0)$ (6 sing. hits)", "#1b4f72", "o", "-"),
        ("singular_(0,1,0)", r"Singular $m_0=(0,1,0)$ (2 sing. hits)", "#b03a2e", "s", "--"),
        ("doubly_singular_(0,0,1)", r"Doubly sing. $m_0=(0,0,1)$ (6 hits)", "#1e8449", "^", "-."),
        ("skew_singular_(0,1,w)", r"Skew sing. $m_0=(0,1,\omega)$ (6 hits)", "#7d3c98", "D", ":"),
    ]
    for key, label, col, mk, ls in styles:
        pts = shint[key]
        Rs = [p["R"] for p in pts]
        errs = [math.log10(max(p["error"], 1e-16)) for p in pts]
        ax1.plot(Rs, errs, label=label, color=col, marker=mk, linestyle=ls, linewidth=1.6, markersize=4.8)

    ax1.set_title(r"(a) Complex 2D Projective Shintani Convergence on $L_{\mathrm{non-ab}}$", fontsize=10.5, pad=8)
    ax1.set_xlabel(r"Box radius $R$ on $\mathcal{U} \cong \mathbb{Z}^2$", fontsize=9.5)
    ax1.set_ylabel(r"$\log_{10}\left|S(R)\,\det(V_L)\,\mathrm{Norm}(y) - 1\right|$", fontsize=9.5)
    ax1.set_xticks(range(1, 10))
    ax1.grid(True, linestyle=":", alpha=0.55)
    ax1.legend(loc="lower left", fontsize=8.0, frameon=True, framealpha=0.92)

    # --- Right Panel: Tropical Fan Sigma_0 U Sigma_1 U Sigma_2 in Log-Modulus Space ---
    eng = EllipticSL3Cocycle("zw", dps=25)
    Zw, Ow = eng.qf.ZERO, eng.qf.ONE
    C_na = [[Zw, Zw, Ow], [Ow, Zw, eng.qf.el(2, 1)], [Zw, Ow, eng.qf.el(0, -2)]]
    U2_na = [[(eng.qf.el(-1, 1) if i == j else Zw) + C_na[i][j] for j in range(3)] for i in range(3)]
    wbar = mp.conj(eng.tau)
    roots = mp.polyroots([mp.mpc(1), 2 * wbar, -2 - wbar, mp.mpc(-1)])
    u2_roots = [(-1 + wbar) + r for r in roots]

    # Log-modulus basis: (log|u_0|, log|u_1|) for u = C^a U2^b
    lA = [float(mp.log(abs(r))) for r in roots]
    lB = [float(mp.log(abs(r))) for r in u2_roots]

    # Draw tropical rays in (X, Y) = (log|u_0|, log|u_1|):
    # Note log|u_2| = -(X + Y).
    # Ray R_01: X = Y > -(X+Y) => X = Y > 0
    # Ray R_12: Y = -(X+Y) > X => X = -2Y, Y > 0
    # Ray R_20: X = -(X+Y) > Y => Y = -2X, X > 0
    L = 11.5
    # Shade sectors lightly
    ax2.fill([0, L, L, 0], [0, L, -2 * L, 0], color="#eaf2f8", alpha=0.65, label=r"$\Sigma_0\ (|u_0|\ \max)$")
    ax2.fill([0, L, -2 * L, 0], [0, L, L, 0], color="#fef9e7", alpha=0.65, label=r"$\Sigma_1\ (|u_1|\ \max)$")
    ax2.fill([0, -2 * L, -2 * L, L], [0, L, -2 * L, -2 * L], color="#f4ecf7", alpha=0.55, label=r"$\Sigma_2\ (|u_2|\ \max)$")

    # Rays
    ax2.plot([0, L], [0, L], color="#c0392b", linewidth=2.4, label=r"$R_{01}$: telesc. $\Sigma_0\to\Sigma_1$ ($-1/\mathrm{Norm}$)")
    ax2.plot([0, -2 * L], [0, L], color="#566573", linewidth=1.3, linestyle="--", label=r"$R_{12}, R_{20}$: $O(e^{-2cR})$ decay")
    ax2.plot([0, L], [0, -2 * L], color="#566573", linewidth=1.3, linestyle="--")

    # Plot unit lattice points (a, b) in [-5, 5]^2 and mark singular hits for m0 = (0, 0, 1)
    A_pows = {a: eng.mat_pow3(C_na, a) for a in range(-5, 6)}
    B_pows = {b: eng.mat_pow3(U2_na, b) for b in range(-5, 6)}
    xs_reg, ys_reg, xs_sing, ys_sing = [], [], [], []
    for a in range(-5, 6):
        for b in range(-5, 6):
            X = a * lA[0] + b * lB[0]
            Y = a * lA[1] + b * lB[1]
            if abs(X) > 10.5 or abs(Y) > 10.5:
                continue
            u = eng.mat_mul3(A_pows[a], B_pows[b])
            if not u[2][0]:  # m0 = (0,0,1) . (u_bar e_0) == 0
                xs_sing.append(X)
                ys_sing.append(Y)
            else:
                xs_reg.append(X)
                ys_reg.append(Y)
    ax2.scatter(xs_reg, ys_reg, s=11, color="#2c3e50", alpha=0.55, zorder=3)
    ax2.scatter(xs_sing, ys_sing, s=68, color="#e74c3c", marker="*", edgecolor="black", linewidth=0.5, zorder=5, label=r"Singular $m_0\cdot \bar{u}e_1=0$ ($K_\varepsilon$ exact)")

    ax2.set_xlim(-10.5, 10.5)
    ax2.set_ylim(-10.5, 10.5)
    ax2.set_title(r"(b) Tropical Fan in Log-Modulus Space $(\log|u_0|, \log|u_1|)$", fontsize=10.5, pad=8)
    ax2.set_xlabel(r"$\log|u_0|$", fontsize=9.5)
    ax2.set_ylabel(r"$\log|u_1|$", fontsize=9.5)
    ax2.legend(loc="lower left", fontsize=7.4, frameon=True, framealpha=0.92)

    plt.tight_layout()
    out_pdf = ROOT / "preprints" / "automorphic-cohomology" / "06-higher-rank-elliptic-sczech-cocycles" / "figures" / "fig8_higher_rank_sl3_shintani.pdf"
    out_pdf.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(out_pdf, format="pdf", bbox_inches="tight")
    plt.close(fig)
    print(f"Wrote publication figure {out_pdf} ({out_pdf.stat().st_size} bytes)")


if __name__ == "__main__":
    main()
