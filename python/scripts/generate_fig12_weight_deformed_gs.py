"""Generate Figure 12 for Paper 10:
(a) Breaking Paper 09's C1 Wall: All 8 Non-Torsion Odd-Genus Gross-Stark p-Units & Class-Order Valuation Law.
(b) Complementary Lower-Height D_16 Unit at D = 905 (lc = 3^3 vs Paper 09's lc = 3^5) Newton Polygon Comparison.

Reproducible pure-matplotlib vector PDF (fixed PDF creation metadata; reads certified JSON from Paper 10 audit).
"""
from __future__ import annotations

import json
from pathlib import Path
import sys
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "python" / "src"))

from ecdlp_barriers.overconvergent_sczech import padic_val


def lower_convex_hull(pts: list[tuple[int, int]]) -> list[tuple[int, int]]:
    hull: list[tuple[int, int]] = []
    for p in sorted(pts):
        while len(hull) >= 2:
            x1, y1 = hull[-2]
            x2, y2 = hull[-1]
            x3, y3 = p
            if (x2 - x1) * (y3 - y1) - (y2 - y1) * (x3 - x1) <= 0:
                hull.pop()
            else:
                break
        hull.append(p)
    return hull


def main() -> None:
    audit_path = ROOT / "python" / "results" / "weight_deformed_gross_stark_audit.json"
    if not audit_path.exists():
        raise FileNotFoundError(f"Missing Paper 10 audit JSON at {audit_path}; run audit_paper10.py first.")
    data = json.loads(audit_path.read_text(encoding="utf-8"))
    genus_units = data["act3_non_torsion_genus_units"]
    d905c = data["act3_D905_complementary_D16_unit"]

    plt.rcParams.update({
        "font.family": "serif",
        "font.size": 9.0,
        "axes.titlesize": 10.0,
        "axes.labelsize": 9.0,
        "legend.fontsize": 7.8,
        "xtick.labelsize": 8.0,
        "ytick.labelsize": 8.0,
    })

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.35), dpi=300)

    # --- Panel (a): All 8 Non-Torsion Odd-Genus p-Units & Class-Order Valuation Law ---
    labels = [
        f"D={u['D']}\n$({u['d_split']})$\n$p={u['p']}$"
        for u in genus_units
    ]
    x = np.arange(len(genus_units))
    ord_vals = [u["ord_p_in_Cl_d_split"] for u in genus_units]
    vlc_vals = [u["lc_p_power"] for u in genus_units]
    w_bar = 0.34

    bars_ord = ax1.bar(
        x - w_bar / 2, ord_vals, width=w_bar, color="#4C72B0", edgecolor="#1E3557",
        linewidth=0.8, label=r"Ideal order $\mathrm{ord}(\mathfrak{p}_p)$ in $\mathrm{Cl}(d_{\mathrm{split}})$"
    )
    bars_vlc = ax1.bar(
        x + w_bar / 2, vlc_vals, width=w_bar, color="#DD8452", edgecolor="#7C3F19",
        linewidth=0.8, label=r"Unit valuation $v_p(\mathrm{lc}) = \mathrm{ord}(\mathfrak{p}_p)/\gcd(2,\mathrm{ord})$"
    )
    # Paper 09 torsion baseline (literally at v_p = 0)
    ax1.axhline(0.0, color="#C44E52", linestyle="--", linewidth=1.1, label=r"Paper 09 weight-2 $(1-\mathrm{Frob}_p)$ norm: torsion ($v_p=0$)")

    # Highlight D = 777 pair completing H_{777}^+
    ax1.axvspan(0.55, 2.45, color="#E8F5E9", alpha=0.55, zorder=0)
    ax1.text(1.5, 8.70, r"$D=777$: completes $H_{777}^+$", ha="center", va="bottom", fontsize=7.5, color="#1B5E20", fontweight="bold")

    for b in bars_ord:
        h_v = b.get_height()
        ax1.text(b.get_x() + b.get_width() / 2, h_v + 0.14, f"{int(h_v)}", ha="center", va="bottom", fontsize=7.4, color="#1E3557")
    for b in bars_vlc:
        h_v = b.get_height()
        ax1.text(b.get_x() + b.get_width() / 2, h_v + 0.14, f"{int(h_v)}", ha="center", va="bottom", fontsize=7.4, color="#7C3F19", fontweight="bold")

    ax1.set_xticks(x)
    ax1.set_xticklabels(labels, fontsize=7.2)
    ax1.set_ylim(-0.35, 12.1)
    ax1.set_yticks([0, 2, 4, 6, 8])
    ax1.set_ylabel("Ideal Class Order / Leading $p$-adic Valuation")
    ax1.set_title("(a) All 8 Non-Torsion Odd-Genus Gross\u2013Stark $p$-Units")
    ax1.grid(axis="y", linestyle=":", alpha=0.45)
    ax1.legend(loc="upper right", frameon=True, framealpha=0.95)

    # --- Panel (b): D = 905 Palindromic Newton Polygons (Paper 09 vs Paper 10 Complementary) ---
    Q_p09 = [243, -144, 546, -257, 745, -257, 546, -144, 243]
    Q_p10 = d905c["Q_palindromic"]  # [27, -18, 72, -41, 89, -41, 72, -18, 27]

    def centered_pts(Q_desc: list[int], p: int) -> list[tuple[int, int]]:
        d = len(Q_desc) - 1
        return [(i, padic_val(Q_desc[d - i], p)) for i in range(d + 1) if Q_desc[d - i] != 0]

    pts09 = centered_pts(Q_p09, 3)
    hull09 = lower_convex_hull(pts09)
    pts10 = centered_pts(Q_p10, 3)
    hull10 = lower_convex_hull(pts10)

    ax2.plot(
        [pt[0] for pt in hull09], [pt[1] for pt in hull09],
        "-o", color="#4C72B0", linewidth=2.0, markersize=6.0,
        label=r"Paper 09 $Q_{905}(w)$ ($\mathrm{lc}=3^5=243$, slopes $[-3,-1,-1,0,0,1,1,3]$)"
    )
    ax2.scatter([pt[0] for pt in pts09], [pt[1] for pt in pts09], color="#4C72B0", alpha=0.35, s=28, zorder=3)

    ax2.plot(
        [pt[0] for pt in hull10], [pt[1] for pt in hull10],
        "-s", color="#DD8452", linewidth=2.2, markersize=6.0,
        label=r"Paper 10 $Q_{905,\mathrm{comp}}(w)$ ($\mathrm{lc}=3^3=27$, slopes $[-1,-1,-1,0,0,1,1,1]$)"
    )
    ax2.scatter([pt[0] for pt in pts10], [pt[1] for pt in pts10], color="#DD8452", alpha=0.45, s=30, zorder=4)

    # Annotate key vertices
    ax2.annotate(r"$(0,5)$", (0, 5), textcoords="offset points", xytext=(7, -3), fontsize=7.6, color="#1E3557")
    ax2.annotate(r"$(0,3)$", (0, 3), textcoords="offset points", xytext=(7, -3), fontsize=7.6, color="#7C3F19")
    ax2.annotate(r"$(3,0)$", (3, 0), textcoords="offset points", xytext=(-6, 7), fontsize=7.6, color="#1E3557")
    ax2.annotate(r"$(5,0)$", (5, 0), textcoords="offset points", xytext=(-6, 7), fontsize=7.6, color="#1E3557")

    # Summary certification badge
    tot = data["summary_totals"]
    badge_txt = (
        f"Certified Paper 10 Totals:\n"
        f"\u2022 {tot['oriented_classes_certified']}/96 classes ({tot['entries_certified']}/16 entries; Artin {tot['artin_exact_closures']}/96, {tot['artin_group_compositions']}/640)\n"
        f"\u2022 {tot['literal_farey_conjugation_checks']}/70 lit. Farey; {tot['gamma0_2_literal_checks']}/32 lit. ({tot['gamma0_2_mod_teich_checks']}/32 mod $\\mu$) $\\Gamma_0(2)$"
    )
    ax2.text(
        0.50, 0.90, badge_txt, transform=ax2.transAxes, ha="center", va="top",
        fontsize=6.9, bbox=dict(boxstyle="round,pad=0.40", facecolor="#F8F9FA", edgecolor="#90A4AE", linewidth=0.8)
    )

    ax2.set_xlim(-0.4, 8.4)
    ax2.set_ylim(-1.75, 5.75)
    ax2.set_xticks(range(9))
    ax2.set_yticks([0, 1, 2, 3, 4, 5])
    ax2.set_xlabel(r"Degree index $i$ of $w^i$ in $Q(w)$")
    ax2.set_ylabel(r"$3$-adic valuation $v_3(c_i)$")
    ax2.set_title(r"(b) $D = 905$ ($D_{16}$, $p=3$): Complementary $(1+\mathrm{Frob}_3)$ Unit")
    ax2.grid(True, linestyle=":", alpha=0.45)
    ax2.legend(loc="lower center", frameon=True, framealpha=0.95, fontsize=7.1)

    fig.tight_layout()
    out_dir = ROOT / "preprints" / "explicit-class-field-theory" / "10-weight-deformed-overconvergent-gross-stark" / "figures"
    out_dir.mkdir(parents=True, exist_ok=True)
    out_pdf = out_dir / "fig12_weight_deformed_gross_stark.pdf"
    fig.savefig(out_pdf, format="pdf", bbox_inches="tight", metadata={"CreationDate": None})
    plt.close(fig)
    print(f"Wrote vector figure to {out_pdf} ({out_pdf.stat().st_size} bytes)")


if __name__ == "__main__":
    main()
