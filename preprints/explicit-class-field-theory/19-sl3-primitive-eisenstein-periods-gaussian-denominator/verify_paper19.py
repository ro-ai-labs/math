#!/usr/bin/env python3
"""
Paper 19 Hardened Certificate & Proof Verifier:
Primitive Eisenstein Periods and a Gaussian Denominator on SL_3(Z).

Zero floating-point arithmetic and zero assert statements (uses require() raising RuntimeError,
so python3 -BO runs 100% of checks cleanly).

Modes:
  python3 -BO verify_paper19.py       # Pure-repo mode (< 1s): authenticates results/paper19_certificates.json
                                      # by SHA-256 and independently re-verifies exact character/Bernoulli/
                                      # Gaussian identities, stabilizer divisibility by 24, SNF/torsion JSON
                                      # invariants, two-cycle primitivity witnesses, and cusp-period ratios.
                                      # Does not independently rebuild Voronoi lattices or prove analytic Sec 5.
  python3 -BO verify_paper19.py --full        # Additionally rebuilds Voronoi + FLINT certificates from tau2_G0dbl_p3.pkl.
  python3 -BO verify_paper19.py --check-lean  # Also runs lean/scripts/run_audit.sh.
"""
import argparse
import hashlib
import json
import math
import os
import subprocess
import sys
import tempfile
from fractions import Fraction

EXPECTED_CERT_JSON_SHA256 = "279c1a4e9db5823d9137aafdebbd8e4acb54748bbe4e74e67785287844ff6c45"
EXPECTED_TAU2_P3_SHA256 = "e506a9a5c04c9a50e8b04e5eb0a814e6878ad116eeef0e487199445f1abe81b3"


def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while True:
            b = f.read(1 << 20)
            if not b:
                break
            h.update(b)
    return h.hexdigest()


def chi11(a):
    r = a % 11
    if r == 0:
        return (0, 0)
    return (1, 0) if r in (1, 3, 4, 5, 9) else (-1, 0)


def chi13(a):
    r = a % 13
    if r == 0:
        return (0, 0)
    if r in (1, 3, 9):
        return (1, 0)
    if r in (2, 5, 6):
        return (0, 1)
    if r in (4, 10, 12):
        return (-1, 0)
    return (0, -1)


def zi_mul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def zi_norm(a):
    return a[0] * a[0] + a[1] * a[1]


def zi_div_exact(a, b):
    nb = zi_norm(b)
    require(nb > 0, "Division by zero in Z[i]")
    nr = a[0] * b[0] + a[1] * b[1]
    ni = a[1] * b[0] - a[0] * b[1]
    require(nr % nb == 0 and ni % nb == 0, f"{a} not divisible by {b} in Z[i]")
    return (nr // nb, ni // nb)


def zi_gcd(a, b):
    while b != (0, 0):
        nb = zi_norm(b)
        nr = a[0] * b[0] + a[1] * b[1]
        ni = a[1] * b[0] - a[0] * b[1]
        qr = (2 * nr + nb) // (2 * nb) if nr >= 0 else -((2 * (-nr) + nb) // (2 * nb))
        qi = (2 * ni + nb) // (2 * nb) if ni >= 0 else -((2 * (-ni) + nb) // (2 * nb))
        q_mul_b = zi_mul((qr, qi), b)
        a, b = b, (a[0] - q_mul_b[0], a[1] - q_mul_b[1])
    if a == (0, 0):
        return a
    while a[0] <= 0 or a[1] < 0:
        a = (-a[1], a[0])
    return a


def is_prime_nat(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def verify_characters_bernoulli_and_gaussian_pole():
    # Character multiplicativity, oddness, chi(3)=1, chi_4(2)=i
    require(chi11(3) == (1, 0), "chi_{-11}(3) != 1")
    for a in range(11):
        c_neg = chi11((11 - a) % 11)
        c_a = chi11(a)
        require(c_neg == (-c_a[0], -c_a[1]), f"chi11 not odd at {a}")
        for b in range(11):
            require(chi11((a * b) % 11) == zi_mul(chi11(a), chi11(b)), f"chi11 not mult at {a},{b}")

    require(chi13(2) == (0, 1) and chi13(3) == (1, 0), "chi_4 generators mismatch")
    for a in range(13):
        c_neg = chi13((13 - a) % 13)
        c_a = chi13(a)
        require(c_neg == (-c_a[0], -c_a[1]), f"chi13 not odd at {a}")
        for b in range(13):
            require(chi13((a * b) % 13) == zi_mul(chi13(a), chi13(b)), f"chi13 not mult at {a},{b}")

    # Generalized Bernoulli polynomials B_{k,chi}
    def eval_B(N, chi_fn):
        out = {}
        for k in (1, 2, 3):
            sr, si = Fraction(0), Fraction(0)
            for a in range(N):
                cr, ci = chi_fn(a)
                if cr == 0 and ci == 0:
                    continue
                x = Fraction(a, N)
                if k == 1:
                    bk = x - Fraction(1, 2)
                elif k == 2:
                    bk = x * x - x + Fraction(1, 6)
                else:
                    bk = x * x * x - Fraction(3, 2) * x * x + Fraction(1, 2) * x
                t = Fraction(N ** (k - 1)) * bk
                sr += cr * t
                si += ci * t
            out[f"B{k}"] = (sr, si)
        return out

    b11 = eval_B(11, chi11)
    require(b11["B1"] == (Fraction(-1), Fraction(0)), "B1(chi11) mismatch")
    require(b11["B2"] == (Fraction(0), Fraction(0)), "B2(chi11) mismatch")
    require(b11["B3"] == (Fraction(18), Fraction(0)), "B3(chi11) mismatch")

    b13 = eval_B(13, chi13)
    require(b13["B1"] == (Fraction(-1), Fraction(-1)), "B1(chi13) mismatch")
    require(b13["B2"] == (Fraction(0), Fraction(0)), "B2(chi13) mismatch")
    require(b13["B3"] == (Fraction(162, 13), Fraction(360, 13)), "B3(chi13) mismatch")

    # Gaussian primes above 13 and pole / conjugate vanishing identities
    varpi = (2, -3)
    varpi_conj = (2, 3)
    require(is_prime_nat(zi_norm(varpi)) and zi_norm(varpi) == 13, "2-3i norm not prime 13")
    require(is_prime_nat(zi_norm(varpi_conj)) and zi_norm(varpi_conj) == 13, "2+3i norm not prime 13")
    require(zi_mul(varpi, varpi_conj) == (13, 0), "(2-3i)(2+3i) != 13")
    require(zi_mul((162, 360), varpi) == zi_mul((13 * 18, 0), (6, 1)), "Pole identity mismatch")

    cubic_sum = (0, 0)
    for a in range(1, 13):
        term = zi_mul(chi13(a), (a ** 3, 0))
        zi_div_exact((term[0] - 1, term[1]), varpi)
        cubic_sum = (cubic_sum[0] + term[0], cubic_sum[1] + term[1])
    zi_div_exact(cubic_sum, varpi_conj)

    # c = 2 smoothing factorization: 2^3 - chi_4(2)^{-1} = 8 + i = (2 - 3i)(1 + 2i)
    inv_chi2 = zi_div_exact((1, 0), chi13(2))
    smooth_c2 = (8 - inv_chi2[0], -inv_chi2[1])
    require(smooth_c2 == (8, 1) and smooth_c2 == zi_mul(varpi, (1, 2)), "c=2 smoothing mismatch")
    return b11, b13


def verify_pure_repo(cert_path):
    require(os.path.exists(cert_path), f"Missing certificate JSON: {cert_path}")
    got_sha = sha256_file(cert_path)
    require(
        got_sha == EXPECTED_CERT_JSON_SHA256,
        f"Certificate JSON SHA-256 mismatch for {cert_path}: got {got_sha}, expected {EXPECTED_CERT_JSON_SHA256}",
    )

    with open(cert_path, "r", encoding="utf-8") as f:
        cert = json.load(f)

    require(cert["inputs"]["tau2_G0dbl_p3_sha256"] == EXPECTED_TAU2_P3_SHA256, "Pinned tau2 SHA mismatch in JSON")
    b11, b13 = verify_characters_bernoulli_and_gaussian_pole()

    # Universal W_3 checks
    uw = cert["universal_W3"]
    require(uw["all_stabilizer_orders_div_24"] is True, "universal_W3 flag mismatch")
    for k_dim, ords in uw["stabilizer_orders"].items():
        require(all(24 % o == 0 for o in ords), f"W3 stabilizer not dividing 24 at dim {k_dim}")

    # Explicit universal cusp torus metadata
    tc = cert["cusp_torus_construction"]
    require(tc["u1"] == [[1, 0, 0], [1, 1, 0], [0, 0, 1]], "u1 mismatch")
    require(tc["v1"] == [[1, 0, 0], [0, 1, 0], [1, 0, 1]], "v1 mismatch")
    require(tc["commutator_num_edges"] == 6 and tc["z_univ_num_faces"] == 9, "Torus metadata mismatch")
    require(tc["z_univ_boundary_num_edges"] == 22, "Z_univ boundary edge count mismatch")
    require(tc["sigma1_coeff"] == -1 and len(tc["sigma1_face"]) == 4, "Sigma1 face mismatch")

    # Stabilized Eisenstein identities
    sei = cert["stabilized_eisenstein_identities"]
    require(sei["kappa_factor"] == [-8, 3], "kappa factor mismatch")
    require(sei["level11_prop_ratio_Q"] == [1, 2], "Level 11 eigenline ratio mismatch")
    require(sei["level13_prop_ratio_Zi_over_2"] == [2, -3], "Level 13 eigenline ratio mismatch")

    for N_str, exp_total_2, exp_d1t_cnt, exp_aug, exp_cgen, exp_norm, exp_sat_cusp in (
        ("11", 280, 14, [2] * 14 + [28], [28, 0], 28, [-24, 0]),
        ("13", 374, 34, [2] * 34 + [8, 16], [8, 8], 128, [-144, -24]),
    ):
        lvl = cert["levels"][N_str]
        require(lvl["N"] == int(N_str), f"Level mismatch at {N_str}")
        require(lvl["counts"]["2"]["total"] == exp_total_2, f"Total face count mismatch at N={N_str}")
        require(lvl["stabilizer_orders_div_24"] is True, f"Stabilizer flag false at N={N_str}")
        for d_key, hist in lvl["stabilizer_order_histograms"].items():
            tot_from_hist = sum(hist.values())
            require(tot_from_hist == lvl["counts"][d_key]["total"], f"Histogram sum mismatch at N={N_str} dim={d_key}")
            require(all(24 % int(o) == 0 for o in hist), f"Stabilizer order not dividing 24 at N={N_str} dim={d_key}")

        require(lvl["H2_surv_torsion"] == [], f"Nonzero H2_surv torsion at N={N_str}")
        require(lvl["nonunit_SNF_D2T"] == [], f"Nonzero SNF(D2^T) at N={N_str}")
        require(lvl["nonunit_SNF_D1T"] == [2] * exp_d1t_cnt, f"SNF(D1^T) mismatch at N={N_str}")
        require(lvl["period_ideal_augmented_nonunit_SNF"] == exp_aug, f"Augmented SNF mismatch at N={N_str}")
        require(lvl["period_ideal_generator_Zi"] == exp_cgen, f"Period generator mismatch at N={N_str}")
        comp_norm = abs(exp_cgen[0]) if N_str == "11" else zi_norm(exp_cgen)
        require(lvl["period_ideal_norm"] == exp_norm and comp_norm == exp_norm, f"Period norm mismatch at N={N_str}")
        require(lvl["dim_ker_U_minus_1_in_H2"] == 1 and lvl["dim_joint_ker_in_H2"] == 1, f"H2 eigenline dim != 1 at N={N_str}")
        require(lvl["dim_ker_D2_cap_ker_U_minus_1_cochain"] == 1, f"Cochain fixed dim != 1 at N={N_str}")
        require(lvl["coboundary_U_minus_I_reduced_den"] == 96, f"Reduced (U-I)phi den != 96 at N={N_str}")
        require(lvl["coboundary_96_in_integral_im_D1"] is True, f"96*(U-I)phi not certified integral at N={N_str}")
        require(lvl["z_cusp_is_cycle"] is True and len(lvl["z_cusp_nonzero"]) == 3, f"z_cusp support mismatch at N={N_str}")
        require(lvl["cusp_period_saturated_Zi"] == exp_sat_cusp, f"Saturated cusp period mismatch at N={N_str}")

        # Exact division raw / normalization_divisor == saturated
        raw_c = tuple(lvl["cusp_period_raw_Zi"])
        norm_d = tuple(lvl["normalization_divisor_Zi"])
        require(zi_div_exact(raw_c, norm_d) == tuple(exp_sat_cusp), f"Raw/norm cusp division mismatch at N={N_str}")
        require(zi_gcd(norm_d, (0, 0)) == tuple(exp_cgen), f"Normalization divisor not associate to c_gen at N={N_str}")

        # Check primitivity witness
        pw = lvl["primitivity_witness"]
        r0, r1 = tuple(pw["raw_periods_Zi"][0]), tuple(pw["raw_periods_Zi"][1])
        s0, s1 = tuple(pw["saturated_periods_Zi"][0]), tuple(pw["saturated_periods_Zi"][1])
        require(zi_div_exact(r0, norm_d) == s0 and zi_div_exact(r1, norm_d) == s1, f"Witness div mismatch at N={N_str}")
        require(zi_gcd(s0, s1) == (1, 0), f"Witness saturated gcd != 1 at N={N_str}")
        require(zi_gcd(r0, r1) == tuple(exp_cgen), f"Witness raw gcd != c_gen at N={N_str}")

        # Verify Bernoulli fields against exact Fractions
        b_ref = b11 if N_str == "11" else b13
        for bk in ("B1", "B2", "B3"):
            jr, ji = lvl["bernoulli"][bk]
            require(
                Fraction(jr[0], jr[1]) == b_ref[bk][0] and Fraction(ji[0], ji[1]) == b_ref[bk][1],
                f"Bernoulli {bk} JSON mismatch at N={N_str}",
            )

    # Verify period proportionality identities:
    # N=11: (-24) = (1/2) * (-8/3 * 18)
    require(Fraction(-24) == Fraction(1, 2) * Fraction(-8, 3) * b11["B3"][0], "Level 11 period ratio failed")
    # N=13: 2 * (-144 - 24i) = -8/3 * (2 - 3i) * B_{3,chi_4} -> cleared: (-8)*(162+360i)*(2-3i) == (3*13)*(2*(-144-24i))
    lhs_13 = zi_mul((-8, 0), zi_mul((162, 360), (2, -3)))
    rhs_13 = zi_mul((3 * 13, 0), zi_mul((2, 0), (-144, -24)))
    require(lhs_13 == rhs_13, f"Level 13 period ratio identity failed: {lhs_13} != {rhs_13}")

    print(
        f"PURE-REPO PASS: verified {os.path.basename(cert_path)} (SHA-256 {got_sha}), "
        "exact Bernoulli/Gaussian identities, stabilizer divisibility by 24, SNF/torsion certificates, "
        "two-cycle primitivity witnesses, and cusp-period eigenline theorems.",
        flush=True,
    )
    return cert


def verify_full(repo_root, cert_ref, tau_pkl=None, build_tau=False):
    builder = os.path.join(repo_root, "src", "sl3_certify_paper19.py")
    require(os.path.exists(builder), f"Missing certificate builder: {builder}")
    with tempfile.TemporaryDirectory() as tmpd:
        out_json = os.path.join(tmpd, "rebuilt_paper19_certificates.json")
        cmd = [sys.executable, "-BO", builder, "--out-json", out_json]
        if tau_pkl is not None:
            cmd.extend(["--tau-pkl", tau_pkl])
        if build_tau:
            cmd.append("--build-tau")
        subprocess.run(cmd, check=True)
        with open(out_json, "r", encoding="utf-8") as f:
            rebuilt = json.load(f)
        require(rebuilt == cert_ref, "Rebuilt --full certificate JSON differs from committed JSON!")
        got_sha = sha256_file(out_json)
        require(
            got_sha == EXPECTED_CERT_JSON_SHA256,
            f"Rebuilt --full JSON SHA-256 mismatch: {got_sha} != {EXPECTED_CERT_JSON_SHA256}",
        )
    print(f"FULL BUILD PASS: exact Voronoi + FLINT reconstruction reproduced SHA-256 {EXPECTED_CERT_JSON_SHA256}.", flush=True)


def run_lean_audit(repo_root):
    audit_sh = os.path.join(repo_root, "lean", "scripts", "run_audit.sh")
    require(os.path.exists(audit_sh), f"Missing Lean audit script: {audit_sh}")
    subprocess.run(["bash", audit_sh], check=True)


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    ap = argparse.ArgumentParser()
    ap.add_argument("--cert-json", default=os.path.join(here, "results", "paper19_certificates.json"))
    ap.add_argument("--full", action="store_true", help="Rebuild from tau2_G0dbl_p3.pkl via FLINT and compare exactly")
    ap.add_argument("--tau-pkl", default=None)
    ap.add_argument("--build-tau", action="store_true")
    ap.add_argument("--check-lean", action="store_true")
    args = ap.parse_args()

    cert = verify_pure_repo(args.cert_json)
    if args.full:
        verify_full(here, cert, tau_pkl=args.tau_pkl, build_tau=args.build_tau)
    if args.check_lean:
        run_lean_audit(here)


if __name__ == "__main__":
    main()
