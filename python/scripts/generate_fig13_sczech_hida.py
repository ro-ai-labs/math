"""Generate Figure 13 for Paper 11:
(a) p-adic Valuation Profiles v_p(alpha_r) of the E_14a1 (p=7) and E_11a1 (p=11) Hida Families
    vs. the Theoretical Integrality Floors r - v_p(r!), highlighting Greenberg-Stevens at r=1
    and all 4 Classical Specializations (f_{2,8}, f_{2,14}^-, Ramanujan's Delta, and E_10 * Delta).
(b) Exact Manin-Zagier Period Polynomials r_Delta^-(X) and r_Delta^+(X) of Ramanujan's Delta
    Recovered via Gamma_0(11) -> SL_2(Z) Corestriction at eps = 10 (including Prime 691).

Reproducible pure-matplotlib vector PDF (fixed PDF creation metadata; reads certified JSON from Paper 11 audit).
Author: Gemini 4 Neon, directed by Mihai Cvasnievschi and reviewed by OpenAI GPT Astra 6.3.
"""
from __future__ import annotations

from fractions import Fraction
import json
from pathlib import Path
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

ROOT = Path(__file__).resolve().parents[2]


def _vp_fact(r: int, p: int) -> int:
    s = 0
    k = p
    while k <= r:
        s += r // k
        k *= p
    return s


def _fmt_frac(val: Fraction) -> str:
    if val.denominator == 1:
        return str(val.numerator)
    return rf"\frac{{{val.numerator}}}{{{val.denominator}}}"


def _fmt_poly_descending(coeffs_by_deg: dict[int, Fraction]) -> str:
    """Format a polynomial cleanly in LaTeX math directly from exact JSON Fraction coefficients."""
    degs = sorted((d for d, c in coeffs_by_deg.items() if c != 0), reverse=True)
    parts: list[str] = []
    for idx, d in enumerate(degs):
        c = coeffs_by_deg[d]
        neg = c < 0
        mag = abs(c)
        sign = ("-" if neg else "") if idx == 0 else (" - " if neg else " + ")
        if d == 0:
            term = _fmt_frac(mag)
        else:
            var = "X" if d == 1 else f"X^{{{d}}}"
            term = var if mag == 1 else f"{_fmt_frac(mag)}{var}"
        parts.append(f"{sign}{term}")
    return "".join(parts) if parts else "0"


def _fmt_antisym_even_poly(coeffs_by_deg: dict[int, Fraction]) -> str:
    """Format a degree-10 even period polynomial compactly, pairing (X^d - X^{10-d}) when exact."""
    pairs = ((10, 0), (8, 2), (6, 4))
    if all(coeffs_by_deg.get(hi, Fraction(0)) == -coeffs_by_deg.get(lo, Fraction(0)) for hi, lo in pairs):
        parts: list[str] = []
        for idx, (hi, lo) in enumerate(pairs):
            c = coeffs_by_deg.get(hi, Fraction(0))
            if c == 0:
                continue
            neg = c < 0
            mag = abs(c)
            sign = ("-" if neg else "") if idx == 0 else (" - " if neg else " + ")
            hi_s = f"X^{{{hi}}}"
            lo_s = "1" if lo == 0 else f"X^{{{lo}}}"
            coeff_s = "" if mag == 1 else _fmt_frac(mag)
            parts.append(rf"{sign}{coeff_s}({hi_s}\!-\!{lo_s})")
        return "".join(parts) if parts else "0"
    return _fmt_poly_descending(coeffs_by_deg)


def main() -> None:
    audit_path = ROOT / "python" / "results" / "all_orders_sczech_hida_audit.json"
    if not audit_path.exists():
        raise FileNotFoundError(f"Missing Paper 11 audit JSON at {audit_path}; run audit_paper11.py first.")
    data = json.loads(audit_path.read_text(encoding="utf-8"))

    e14 = data["act23_E14a1_hida_family"]
    e11 = data["act23_E11a1_hida_family_and_delta_periods"]

    v7 = e14["CuspM"]["v7_alphas"]
    v11 = e11["CuspM"]["v11_alphas"]
    max_r7 = len(v7) - 1
    max_r11 = len(v11) - 1
    max_r = max(max_r7, max_r11)
    max_v = max(max(v7), max(v11))
    r7 = np.arange(len(v7))
    r11 = np.arange(len(v11))
    floor7 = [int(r - _vp_fact(int(r), 7)) for r in r7]
    floor11 = [int(r - _vp_fact(int(r), 11)) for r in r11]

    plt.rcParams.update({
        "font.family": "serif",
        "font.size": 9.0,
        "axes.titlesize": 9.8,
        "axes.labelsize": 8.8,
        "legend.fontsize": 7.5,
        "xtick.labelsize": 8.0,
        "ytick.labelsize": 8.0,
    })

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.4, 4.45), dpi=300)

    # --- Panel (a): p-adic Valuation Profile of alpha_p(eps) = A_p(2 + eps) ---
    ax1.plot(
        r7, floor7, "--", color="#4C72B0", alpha=0.55, linewidth=1.3,
        label=r"Integrality floor $r - v_7(r!)$ ($p=7$)",
    )
    ax1.plot(
        r11, floor11, ":", color="#C44E52", alpha=0.70, linewidth=1.5,
        label=r"Integrality floor $r - v_{11}(r!)$ ($p=11$)",
    )
    ax1.plot(
        r7, v7, "-o", color="#2B5B84", linewidth=2.0, markersize=5.6,
        label=rf"$E_{{14a1}}$ ($\Gamma_0(14)$, $p=7$): $v_7(\alpha_r)$ ($r=0..{max_r7}$)",
    )
    ax1.plot(
        r11, v11, "-s", color="#B83A2D", linewidth=2.0, markersize=5.2,
        markerfacecolor="white", markeredgewidth=1.6,
        label=rf"$E_{{11a1}}$ ($\Gamma_0(11)$, $p=11$): $v_{{11}}(\alpha_r)$ ($r=0..{max_r11}$)",
    )

    # Highlight order-1 Greenberg-Stevens point
    ax1.annotate(
        r"$r=1$: $\alpha_1 = -\frac{1}{2}\mathcal{L}_p(E)$" + "\n(Greenberg\u2013Stevens)",
        xy=(1, v7[1]), xytext=(2.2, 0.35),
        fontsize=7.3, color="#222222",
        arrowprops=dict(arrowstyle="->", color="#444444", lw=0.9),
        bbox=dict(boxstyle="round,pad=0.25", facecolor="#FFFDE7", edgecolor="#BDBDBD", lw=0.7),
    )

    # Highlight factorial plateaux at r=7 (p=7) and r=11 (p=11) when present in JSON
    if max_r7 >= 7:
        ax1.annotate(
            rf"$7 - v_7(7!) = {floor7[7]}$",
            xy=(7, v7[7]), xytext=(7.55, 4.55),
            fontsize=7.2, color="#2B5B84",
            arrowprops=dict(arrowstyle="->", color="#2B5B84", lw=0.85),
        )
    if max_r11 >= 11:
        ax1.annotate(
            rf"$11 - v_{{11}}(11!) = {floor11[11]}$",
            xy=(11, v11[11]), xytext=(9.85, 7.65),
            fontsize=7.2, color="#B83A2D",
            arrowprops=dict(arrowstyle="->", color="#B83A2D", lw=0.85),
        )

    # Classical specialization summary badge (bottom right), populated from JSON precisions
    spec_p7 = e14["spec_prec"]
    spec_p11 = e11["spec_prec"]
    spec_txt = (
        "Classical Specializations Certified:\n"
        + rf"$\bullet\; p=7$: $k=8\to \eta^8\eta(2\tau)^8$, $k=14\to f_{{2,14}}^-$ (mod $7^{{{spec_p7}}}$)"
        + "\n"
        + rf"$\bullet\; p=11$: $k=12\to \Delta$, $k=22\to E_{{10}}\Delta$ (mod $11^{{{spec_p11}}}$)"
    )
    ax1.text(
        0.98, 0.04, spec_txt, transform=ax1.transAxes, ha="right", va="bottom",
        fontsize=6.8,
        bbox=dict(boxstyle="round,pad=0.36", facecolor="#F8F9FA", edgecolor="#90A4AE", lw=0.8),
    )

    ax1.set_xlim(-0.4, max_r + 0.5)
    ax1.set_ylim(-0.5, max_v + 0.8)
    ax1.set_xticks(range(0, max_r + 1))
    ax1.set_yticks(range(0, max_v + 1, 2))
    ax1.set_xlabel(r"Weight-deformation order $r$ in $\alpha_p(\varepsilon) = A_p(2+\varepsilon) = \sum_{r\geq 0} \alpha_r \varepsilon^r$")
    ax1.set_ylabel(r"$p$-adic valuation $v_p(\alpha_r)$")
    ax1.set_title(r"(a) All-Orders Hida Eigenvalue Valuations ($E_{14a1}$ and $E_{11a1}$)")
    ax1.grid(True, linestyle=":", alpha=0.45)
    ax1.legend(loc="upper left", frameon=True, framealpha=0.95)

    # --- Panel (b): Exact Manin-Zagier Period Polynomials of Ramanujan's Delta (read from certified JSON!) ---
    odd_rec = e11["CuspM"]["delta_period_polynomial"]
    even_rec = e11["CuspP"]["delta_period_polynomial"]
    odd_degs = (1, 3, 5, 7, 9)
    even_degs = (0, 2, 4, 6, 8, 10)
    odd_coeffs = [Fraction(s) for s in odd_rec["period_poly_coeffs_j1_3_5_7_9"]]
    even_coeffs = [Fraction(s) for s in even_rec["period_poly_coeffs_j0_2_4_6_8_10"]]
    odd_map = dict(zip(odd_degs, odd_coeffs))
    even_map = dict(zip(even_degs, even_coeffs))
    odd_latex = _fmt_poly_descending(odd_map)
    even_latex = _fmt_antisym_even_poly(even_map)
    X = np.linspace(-1.05, 1.05, 600)
    r_odd = sum(float(c) * (X ** j) for c, j in zip(odd_coeffs, odd_degs))
    r_even = sum(float(c) * (X ** j) for c, j in zip(even_coeffs, even_degs))
    even_intercept = float(even_coeffs[0])

    ax2_r = ax2.twinx()

    l1, = ax2.plot(
        X, r_odd, "-", color="#2B5B84", linewidth=2.1,
        label=rf"$r_\Delta^-(X) = {odd_latex}$ (left)",
    )
    l2, = ax2_r.plot(
        X, r_even, "--", color="#C44E52", linewidth=2.1,
        label=rf"$r_\Delta^+(X) = {even_latex}$ (right)",
    )
    ax2.axhline(0.0, color="#888888", linewidth=0.7, linestyle=":")
    ax2.axvline(0.0, color="#888888", linewidth=0.7, linestyle=":")

    # Mark exact rational intercept r_Delta^+(0) from JSON and vanishing at X = +-1/2
    ax2_r.scatter([0.0], [even_intercept], color="#C44E52", s=40, zorder=5)
    ax2_r.annotate(
        rf"$r_\Delta^+(0) = {even_coeffs[0].numerator}/{even_coeffs[0].denominator}$",
        xy=(0.0, even_intercept), xytext=(0.17, -0.042),
        fontsize=7.6, color="#9E2A2B", fontweight="bold",
        arrowprops=dict(arrowstyle="->", color="#9E2A2B", lw=0.95),
        bbox=dict(boxstyle="round,pad=0.22", facecolor="#FFF5F5", edgecolor="#C44E52", lw=0.7),
    )

    ax2.scatter([-0.5, 0.5], [0.0, 0.0], color="#2B5B84", s=26, zorder=5)
    ax2.annotate(
        r"$r_\Delta^-(\pm\frac{1}{2}) = 0$",
        xy=(0.5, 0.0), xytext=(0.53, 0.68),
        fontsize=7.3, color="#1E3557",
        arrowprops=dict(arrowstyle="->", color="#1E3557", lw=0.85),
    )

    # Box explaining exact origin of 691 from T_2 on SL_2(Z), derived entirely from JSON
    per_prec = e11["period_prec"]
    t2_eis_12 = data["act1_all_orders_eisenstein_and_coupling"]["Gamma0_11_p11"]["T2_at_weight_12"]
    tau2_delta = data["classical_eigenforms"]["Delta"]["a2"]
    denom_t2 = even_rec["T2_eisenstein_denom_2049_plus_24"]
    p691 = even_rec["ramanujan_prime_factor"]
    cofac = denom_t2 // p691
    p691_txt = (
        rf"Corestriction $\mathrm{{Cor}}_{{\Gamma_0(11)}}^{{\mathrm{{SL}}_2(\mathbb{{Z}})}}$ at $\varepsilon=10$ (mod $11^{{{per_prec}}}$):"
        + "\n"
        + rf"$T_2(e_0-e_{{10}}) - \tau(2)(e_0-e_{{10}}) = ({t2_eis_12} + {-tau2_delta})(e_0-e_{{10}})$"
        + "\n"
        + rf"$\Rightarrow\; {denom_t2} = {cofac} \times \mathbf{{{p691}}}$ (Ramanujan congruence!)"
    )
    ax2.text(
        0.50, 0.03, p691_txt, transform=ax2.transAxes, ha="center", va="bottom",
        fontsize=6.8,
        bbox=dict(boxstyle="round,pad=0.35", facecolor="#F8F9FA", edgecolor="#90A4AE", lw=0.8),
    )

    ax2.set_xlim(-1.05, 1.05)
    ax2.set_ylim(-1.32, 1.30)
    ax2_r.set_ylim(-0.132, 0.130)
    ax2.set_xlabel(r"Polynomial variable $X$")
    ax2.set_ylabel(r"Odd period polynomial $r_\Delta^-(X)$", color="#2B5B84")
    ax2_r.set_ylabel(r"Even period polynomial $r_\Delta^+(X)$", color="#B83A2D")
    ax2.tick_params(axis="y", labelcolor="#2B5B84")
    ax2_r.tick_params(axis="y", labelcolor="#B83A2D")
    ax2.set_title("(b) Exact Manin\u2013Zagier Period Polynomials of Ramanujan's $\\Delta$")
    ax2.grid(True, linestyle=":", alpha=0.4)

    lines = [l1, l2]
    labels = [ln.get_label() for ln in lines]
    ax2.legend(lines, labels, loc="upper center", frameon=True, framealpha=0.95, fontsize=6.9)

    fig.tight_layout()
    out_dir = ROOT / "preprints" / "explicit-class-field-theory" / "11-all-orders-weight-deformed-sczech-hida" / "figures"
    out_dir.mkdir(parents=True, exist_ok=True)
    out_pdf = out_dir / "fig13_sczech_hida_families.pdf"
    fig.savefig(out_pdf, format="pdf", bbox_inches="tight", metadata={"CreationDate": None})
    plt.close(fig)
    print(f"Wrote vector figure to {out_pdf} ({out_pdf.stat().st_size} bytes)")


if __name__ == "__main__":
    main()
