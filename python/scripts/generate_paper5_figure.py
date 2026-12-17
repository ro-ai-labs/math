"""Generate Figure 7 (Paper 5, v3.3.0):
  (a) Pure-Integer Sczech Cup-Product 100% Surjection onto Mod-q Torsion Bianchi Cohomology
      across D in {-3, -4, -7} (distinguishing unliftable absolutely irreducible Scholze
      torsion eigenspaces from Eisenstein torsion controls).
  (b) Characteristic-0 Central L-Value Dichotomy L(E/K, 1) & Odd-Prime Lutz Rank >= 1
      Certificates across all 12 certified elliptic curves over Q(i) and Q(sqrt(-7)).

Reads strictly from results/bianchi_torsion_and_lvalues_audit.json.
"""
from __future__ import annotations

import json
import pathlib
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

ROOT = pathlib.Path(__file__).resolve().parents[1]
AUDIT_PATH = ROOT / "results" / "bianchi_torsion_and_lvalues_audit.json"
FIG_DIR = ROOT.parent / "preprints" / "automorphic-cohomology" / "05-bianchi-sczech-torsion-and-bsd" / "figures"
OUT_PDF = FIG_DIR / "fig7_bianchi_torsion_and_bsd.pdf"
OUT_PNG = FIG_DIR / "fig7_bianchi_torsion_and_bsd.png"


def main() -> None:
    data = json.loads(AUDIT_PATH.read_text(encoding="utf-8"))

    # Verify JSON contains expected 5 surjective mod-q Hecke manifolds and 12 L-values
    L_vals = data["bianchi_central_L_values"]
    assert len(L_vals) == 12
    assert data["abs_irreducibility_certificates"]["Z_i_5plus2i_mod3"]["absolutely_irreducible_over_Fq_bar"]
    assert data["abs_irreducibility_certificates"]["Z_i_6plusi_mod5"]["absolutely_irreducible_over_Fq_bar"]

    # Map torsion census entries by (ring, tuple(level), q)
    census_map = {}
    for entry in data["torsion_cohomology_census"]:
        for q_str, m in entry["moduli"].items():
            census_map[(entry["ring"], tuple(entry["level"]), int(q_str))] = (entry, m)

    plt.rcParams.update({
        "font.family": "DejaVu Sans",
        "font.size": 9.2,
        "axes.titlesize": 10.5,
        "axes.labelsize": 9.5,
        "axes.edgecolor": "#333333",
        "axes.linewidth": 0.8,
    })

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(14.0, 5.7), gridspec_kw={"width_ratios": [1.10, 1.0]})
    fig.patch.set_facecolor("white")

    # =========================================================================
    # Panel (a): 5 Surjective Torsion Manifolds across D in {-3, -4, -7}
    # =========================================================================
    panel_a_specs = [
        ("$\\mathbb{Z}[i]$ 6+i  ($N=37, q=5$)\nacuspidal, $5 \\nmid 37\\pm 1$".replace("\\nmid", "∤"), ("zi", (6, 1), 5), "irred", "Abs. Irred. $\\overline{\\mathbb{F}}_5$"),
        ("$\\mathbb{Z}[i]$ 5+2i  ($N=29, q=3$)\nacuspidal ($b_1^{\\mathrm{cusp}}=0$)", ("zi", (5, 2), 3), "irred", "Abs. Irred. $\\overline{\\mathbb{F}}_3$"),
        ("$\\mathbb{Z}[i]$ 4+i  ($N=17, q=3$)\ncuspidal ($b_1^{\\mathrm{cusp}}=4$)", ("zi", (4, 1), 3), "non_eis", "$\\equiv E_{4+i}\\,\\mathrm{mod}\\, 3$"),
        ("$\\mathbb{Z}[\\omega]$ 5+2$\\omega$  ($N=19, q=5$)\nacuspidal ($b_1^{\\mathrm{cusp}}=0$)", ("zw", (5, 2), 5), "eis_tors", "Eisenstein torsion"),
        ("$\\mathcal{O}_{-7}$ 1+2$\\tau_7$  ($N=11, q=5$)\ncuspidal ($b_1^{\\mathrm{cusp}}=6$)", ("o7", (1, 2), 5), "eis_tors", "Berger Eis. ($5\\mid 10$)"),
    ]

    y_pos = np.arange(len(panel_a_specs))[::-1]
    c_eis = "#4C6A92"
    c_cusp = "#2A9D8F"
    c_irred = "#D62828"
    c_noneis = "#E76F51"
    c_eistors = "#E9C46A"

    for idx, (lbl, key, kind, tag) in enumerate(panel_a_specs):
        ent, mod = census_map[key]
        eis_d = mod["bdry_rank_Fq"]
        cusp_d = ent["b1_cusp_Q"]
        tors_d = mod["dim_H1_tors_Fq"]
        tot_d = mod["sczech_cup_rank_Fq"]
        assert tot_d == mod["dim_H2_Fq"] == eis_d + cusp_d + tors_d

        y = y_pos[idx]
        ax1.barh(y, eis_d, height=0.58, color=c_eis, edgecolor="white", linewidth=0.7,
                 label="Eisenstein $H^2_{\\mathrm{Eis}}$" if idx == 0 else None)
        if cusp_d > 0:
            ax1.barh(y, cusp_d, left=eis_d, height=0.58, color=c_cusp, edgecolor="white", linewidth=0.7,
                     label="Char-0 cuspidal $H^2_{\\mathrm{cusp}}$" if idx == 2 else None)
        t_col = c_irred if kind == "irred" else (c_noneis if kind == "non_eis" else c_eistors)
        t_lbl = (
            "Unliftable Abs. Irred. Scholze $H^2[q]$" if idx == 0 else (
                "Non-Eis. congruent $H^2[q]$" if idx == 2 else (
                    "Eisenstein torsion $H^2[q]$" if idx == 3 else None
                )
            )
        )
        ax1.barh(y, tors_d, left=eis_d + cusp_d, height=0.58, color=t_col, edgecolor="white", linewidth=0.7,
                 label=t_lbl)
        # Annotate torsion count inside bar if wide enough
        if tors_d >= 3:
            ax1.text(eis_d + cusp_d + tors_d / 2.0, y, f"+{tors_d}", color="white" if kind == "irred" else "#222222",
                     ha="center", va="center", fontweight="bold", fontsize=8.8)
        ax1.text(tot_d + 0.45, y, f"{tot_d}/{tot_d} (100%)\n{tag}", va="center", ha="left",
                 fontsize=8.2, color="#8B0000" if kind == "irred" else "#222222",
                 fontweight="bold" if kind == "irred" else "normal")

    ax1.set_yticks(y_pos)
    ax1.set_yticklabels([s[0] for s in panel_a_specs], fontsize=8.5)
    ax1.set_xlim(0, 36.5)
    ax1.set_xlabel("Cohomology dimension $\\dim_{\\mathbb{F}_q} H^2(\\Gamma_{\\mathfrak{p}}, \\mathbb{F}_q)$")
    ax1.set_title("(a) 100% Sczech Cup Surjection onto Torsion Cohomology", fontweight="bold", pad=10)
    ax1.grid(axis="x", linestyle="--", alpha=0.35)
    ax1.spines["top"].set_visible(False)
    ax1.spines["right"].set_visible(False)
    ax1.legend(
        loc="upper center",
        bbox_to_anchor=(0.48, -0.15),
        ncol=2,
        fontsize=7.8,
        frameon=True,
        framealpha=0.95,
        edgecolor="#CCCCCC",
    )

    # =========================================================================
    # Panel (b): Characteristic-0 Central L-Value Dichotomy (12 Certified Curves)
    # =========================================================================
    # Order: 8 HIT curves, then 1 local Steinberg MISSED, then 3 rank>=1 MISSED
    label_map = [
        ("24a1 [Z[i] 3, V3*sgn, HIT 3/3]", "24a1 ($\\mathbb{Z}[i]$ 3)", "hit", "HIT 3/3"),
        ("E_{4+i} [Z[i] 4+i, sgn+V3, HIT 4/4]", "$E_{4+i}$ ($\\mathbb{Z}[i]$ 4+i)", "hit", "HIT 4/4"),
        ("E_{5+4i}^HIT [Z[i] 5+4i, sgn+V3, HIT 4/4]", "$E_{5+4i}^{\\mathrm{HIT}}$ ($\\mathbb{Z}[i]$ 5+4i)", "hit", "HIT 4/4 (3-tors)"),
        ("56a1 [Z[i] 7, V3*sgn-B, HIT 3/3]", "56a1 ($\\mathbb{Z}[i]$ 7)", "hit", "HIT 3/3"),
        ("E_{7+2i}^HIT [Z[i] 7+2i, V2+V3, HIT 5/5]", "$E_{7+2i}^{\\mathrm{HIT}}$ ($\\mathbb{Z}[i]$ 7+2i)", "hit", "HIT 5/5 ($a_{1+i}=+1$)"),
        ("14a1 [O_{-7} 1-2t, stdxstd, HIT 4/4]", "14a1 ($\\mathcal{O}_{-7}$ $1-2\\tau_7$)", "hit", "HIT 4/4"),
        ("E_{1+2t}^(1) [O_{-7} 1+2t, stdxstd, HIT 4/4]", "$E_{1+2\\tau_7}^{(1)}$ ($\\mathcal{O}_{-7}$)", "hit", "HIT 4/4"),
        ("E_{1+2t}^(2) [O_{-7} 1+2t, sgnxstd, HIT 2/2]", "$E_{1+2\\tau_7}^{(2)}$ ($\\mathcal{O}_{-7}$)", "hit", "HIT 2/2"),
        ("14a1 [Z[i] 7, V2+V3, MISSED 0/5, a_{1+i}=-1]", "14a1 ($\\mathbb{Z}[i]$ 7)", "local", "MISS 0/5 ($a_{1+i}=-1$)"),
        ("E_{5+4i}^MISSED [Z[i] 5+4i, V3*sgn, MISSED 0/3]", "$E_{5+4i}^{\\mathrm{MISS}}$ ($V_3\\varepsilon$)", "rank1", "$\\varepsilon=-1$, $L=0$, rk$\\geq$1 ($13^2$)"),
        ("56b1 [Z[i] 7, V3*sgn-A, MISSED 0/3]", "56b1 ($\\mathbb{Z}[i]$ 7, $V_3\\varepsilon$)", "rank1", "$\\varepsilon=-1$, $L=0$, rk$\\geq$1 ($17^2$)"),
        ("E_{7+2i}^MISSED [Z[i] 7+2i, V3*sgn, MISSED 0/3]", "$E_{7+2i}^{\\mathrm{MISS}}$ ($V_3\\varepsilon$)", "rank1", "$\\varepsilon=-1$, $L=0$, rk$\\geq$1 ($29^2$)"),
    ]
    lv_by_name = {x["name"]: x for x in L_vals}
    y2 = np.arange(len(label_map))[::-1]

    for i, (key, short_lbl, grp, note) in enumerate(label_map):
        rec = lv_by_name[key]
        val = rec["L_E_K_1"]
        y = y2[i]
        if grp == "hit":
            ax2.barh(y, val, height=0.62, color="#2A9D8F", edgecolor="white", linewidth=0.6,
                     label="HIT ($\\varepsilon=+1, L>0$)" if i == 0 else None)
            ax2.text(val + 0.025, y, f"{val:.3f}  [{note}]", va="center", ha="left", fontsize=7.8, color="#1B4332")
        elif grp == "local":
            ax2.barh(y, val, height=0.62, color="#E9A820", edgecolor="white", linewidth=0.6,
                     label="MISSED: local $a_{1+i}=-1$")
            ax2.text(val + 0.025, y, f"{val:.3f}  [{note}]", va="center", ha="left", fontsize=7.8, color="#7A4F00")
        else:
            ax2.scatter([0.015], [y], color="#D62828", s=58, zorder=5, marker="D",
                        label="MISSED $V_3\\varepsilon$: $\\varepsilon=-1, L=0$, rk$\\geq$1" if i == 9 else None)
            ax2.text(0.055, y, note, va="center", ha="left", fontsize=8.0, color="#8B0000", fontweight="bold")

    ax2.axhline(3.5, color="#888888", linestyle=":", linewidth=0.9)
    ax2.axhline(2.5, color="#888888", linestyle=":", linewidth=0.9)
    ax2.set_yticks(y2)
    ax2.set_yticklabels([s[1] for s in label_map], fontsize=8.1)
    ax2.set_xlim(0, 1.58)
    ax2.set_xlabel("Certified central $L$-value $L(E/K, 1)$ (FE spread $\\leq 4.6\\times 10^{-12}$)")
    ax2.set_title("(b) Characteristic-0 Central $L$-Value & Rank Dichotomy", fontweight="bold", pad=10)
    ax2.grid(axis="x", linestyle="--", alpha=0.35)
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)
    handles, labels = ax2.get_legend_handles_labels()
    # Put HIT first, local MISSED second, rank>=1 MISSED third (matching top-to-bottom order)
    order = [1, 2, 0]
    ax2.legend(
        [handles[k] for k in order],
        [labels[k] for k in order],
        loc="lower right",
        fontsize=7.6,
        frameon=True,
        framealpha=0.95,
        edgecolor="#CCCCCC",
    )

    plt.tight_layout(pad=1.5)
    OUT_PDF.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(OUT_PDF, format="pdf", bbox_inches="tight")
    fig.savefig(OUT_PNG, format="png", dpi=220, bbox_inches="tight")
    print(f"[OK] Saved {OUT_PDF} and {OUT_PNG}")


if __name__ == "__main__":
    main()
