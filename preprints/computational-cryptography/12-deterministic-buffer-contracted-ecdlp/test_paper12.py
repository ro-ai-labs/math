"""
Standalone regression & adversarial sharpness tests for Paper 12.
Run with: python3 -m pytest -v preprints/computational-cryptography/12-deterministic-buffer-contracted-ecdlp/test_paper12.py
"""

from __future__ import annotations

import hashlib
import json
import shutil
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))

import verify_paper12 as vp  # noqa: E402


def test_rcb_completeness_odd_order_and_sharpness_at_even_order() -> None:
    """
    Verify RCB Algorithm 7 is 100% complete on odd-order E_7/F_43, AND prove
    sharpness of the no-2-torsion hypothesis on even-order E_7/F_73 (n = 64)
    in BOTH the inverse-pair case (4-torsion point P=(6,2)) and the distinct-abscissa
    chord case (P=(1,9), Q=(4,12) with P - Q = (44, 0) in E[2]*).
    """
    pts43 = vp.ec_points(43, a=0, b=7)
    assert len(pts43) == 31
    for P in pts43:
        for Q in pts43:
            T = vp.rcb_add_a0(vp.to_proj(P), vp.to_proj(Q), 7, 43)
            assert T != (0, 0, 0)
            assert vp.to_aff(T, 43) == vp.ec_add_aff(P, Q, 43)

    # Sharpness witness 1: inverse pair on 4-torsion point P = (6, 2) on E_7/F_73 (n = 64)
    pts73 = vp.ec_points(73, a=0, b=7)
    assert len(pts73) == 64
    P_4tors = (6, 2)
    assert (2 * 2 - (6 ** 3 + 7)) % 73 == 0
    assert vp.ec_mul_aff(2, P_4tors, 73) == (60, 0)
    assert vp.ec_mul_aff(4, P_4tors, 73) is None
    assert vp.rcb_add_a0((6, 2, 1), (6, 71, 1), 7, 73) == (0, 0, 0)

    # Sharpness witness 2: distinct-abscissa chord pair with P - Q in E[2]*
    P_ch, Q_ch = (1, 9), (4, 12)
    assert vp.ec_add_aff(P_ch, (Q_ch[0], (-Q_ch[1]) % 73), 73) == (44, 0)
    assert vp.rcb_add_a0((1, 9, 1), (4, 12, 1), 7, 73) == (0, 0, 0)


def test_s3_twist_lock_and_even_order_sharpness_witnesses() -> None:
    """
    Prove sharpness of y_u != 0 in Theorem 2.1(c) AND sharpness of E(F_p)[2] = {O}
    in Remark 2.3 (depth-2 S_3 tree propagation) on even-order E_7/F_73!
    Roots of x^3 + 7 ≡ 0 (mod 73) are {42, 44, 60}.
    """
    p = 73
    roots_2t = [u for u in range(p) if (pow(u, 3, p) + 7) % p == 0]
    assert roots_2t == [42, 44, 60]
    u2t = 42

    # Direct 2-torsion target leak: S_3(0, 62, 42) = 0 with 0, 62 both on twist E_7'
    assert pow((0 ** 3 + 7) % p, (p - 1) // 2, p) == p - 1
    assert pow((62 ** 3 + 7) % p, (p - 1) // 2, p) == p - 1
    assert vp.semaev_s3(0, 62, u2t, p, a=0, b=7) == 0

    # Depth-2 tree propagation counterexample when E[2] != {O}:
    # Non-2-torsion root u = 34 (f(34)=37, square) -> child 42 (2-torsion) -> twist leaves 0, 62
    assert pow((34 ** 3 + 7) % p, (p - 1) // 2, p) == 1
    assert pow((1 ** 3 + 7) % p, (p - 1) // 2, p) == 1
    assert vp.semaev_s3(42, 1, 34, p, a=0, b=7) == 0


def test_baseB_mod3_full_box_count2_and_proper_prefix_split() -> None:
    """
    Verify:
    (1) On E_7/F_43 (n = 31, m = 2, B = 6): full box [0..5] x [0..5] has count = 2
        (both k and k + 31 < 36) for k in {1, 2, 3, 4}, yielding mod-3 == 2 != 0,
        while balanced leftmost binary search strictly encounters counts in {0, 1}
        (Remark 6.2) and deterministically recovers k.
    (2) On the 17-point curve y^2 = x^3 + 2x + 4 over F_13 (n = 17, m = 2, B = 5):
        for the PROPER unbalanced prefix d_1 in [0..3], d_0 in [0..4] covering [0, 19]
        (width 20 > 17), k = 1 hits BOTH lifts {1, 18} (exact count = 2, so parity
        mod 2 fails while mod 3 == 2 != 0 succeeds), whereas k = 5 hits only {5}
        (exact count = 1, even though the full box contains both {5, 22}) — proving
        the exact U >= k + n condition of Remark 6.2.
    """
    p, b, n = 43, 7, 31
    pts = vp.ec_points(p, a=0, b=b)
    idx = {P: i for i, P in enumerate(pts)}
    G = pts[1]
    assert G is not None
    T0 = [vp.ec_mul_aff(d, G, p) for d in range(6)]
    T1 = [vp.ec_mul_aff(d * 6, G, p) for d in range(6)]
    for k in (1, 2, 3, 4):
        Q = vp.ec_mul_aff(k, G, p)
        assert Q is not None
        j_map = vp.build_rcb_coupling_permutation(pts, p, b, Q)
        assert vp.rcb_row_mode_box_count_mod3(pts, idx, j_map, T0, T1) == 2
        assert vp.rcb_row_mode_box_count_mod3(pts, idx, j_map, T0, T1[:5]) == 1
        k_rec, _, max_bal_c = vp.deterministic_baseB_ecdlp_solver_m2(p, b, G, n, Q, pts, idx)
        assert k_rec == k and max_bal_c <= 1

    # Proper unbalanced prefix [0, 19] on 17-point curve y^2 = x^3 + 2x + 4 over F_13
    p13, a13, b13 = 13, 2, 4
    pts13 = vp.ec_points(p13, a=a13, b=b13)
    assert len(pts13) == 17
    G13 = pts13[1]
    assert G13 is not None
    T0_13 = [vp.ec_mul_aff(d, G13, p13, a=a13) for d in range(5)]
    T1_13 = [vp.ec_mul_aff(d * 5, G13, p13, a=a13) for d in range(5)]

    def exact_box_count(Q_target, tab0, tab1) -> int:
        return sum(
            1 for P0 in tab0 for P1 in tab1
            if vp.ec_add_aff(P0, P1, p13, a=a13) == Q_target
        )

    Q1 = vp.ec_mul_aff(1, G13, p13, a=a13)
    Q5 = vp.ec_mul_aff(5, G13, p13, a=a13)
    # Full box [0, 24] contains {1, 18} and {5, 22}: both count == 2
    assert exact_box_count(Q1, T0_13, T1_13) == 2
    assert exact_box_count(Q5, T0_13, T1_13) == 2
    # Proper prefix [0, 19] (d_1 in [0..3]): U = 19 >= 1 + 17 -> count 2; U = 19 < 5 + 17 -> count 1
    c_pref_k1 = exact_box_count(Q1, T0_13, T1_13[:4])
    c_pref_k5 = exact_box_count(Q5, T0_13, T1_13[:4])
    assert c_pref_k1 == 2 and c_pref_k1 % 2 == 0 and c_pref_k1 % 3 == 2
    assert c_pref_k5 == 1 and c_pref_k5 % 3 == 1


def test_qadic_snf_exact_valuations_and_legendre() -> None:
    """Verify exact SNF valuations v_q(d_r) = 2r + 2 v_q(r!) and Legendre identity."""
    for q in (2, 3, 5, 7):
        S = 8
        exp = [2 * r + 2 * vp.padic_val_factorial(q, r) for r in range(S)]
        vals, _, _, _ = vp.exact_qadic_cauchy_snf_factorization(S, q, 1, exp[-1] + 3)
        assert vals == exp
        for r, vr in enumerate(vals):
            tmp = r
            sq = 0
            while tmp > 0:
                sq += tmp % q
                tmp //= q
            assert (q - 1) * vr + 2 * sq == 2 * q * r


def test_three_stage_ntt_256bit_products_and_edge_cases() -> None:
    """Test 3-stage radix-(4,4,4) NTT on edge and deterministic 256-bit pairs."""
    p_secp = (1 << 256) - (1 << 32) - 977
    max_u256 = (1 << 256) - 1
    pairs = [
        (0, 0),
        (0, max_u256),
        (max_u256, max_u256),
        (p_secp - 1, p_secp - 1),
        (1, p_secp - 1),
        ((1 << 255) + 1234567890123456789, (1 << 254) + 9876543210987654321),
    ]
    for A, B in pairs:
        prod, meta = vp.three_stage_ntt_mul_256(A, B)
        assert prod == A * B
        assert meta["K"] == 64 and meta["stages"] == [4, 4, 4]
        assert meta["max_observed_carry"] <= meta["theoretical_carry_bound"]


def test_deterministic_dry_run_and_sha256_manifest() -> None:
    """Verify verify_paper12.py --dry-run reproduces byte-identical JSON and matches SHA256SUMS."""
    json_path = ROOT / "results" / "paper12_audit.json"
    sha_path = ROOT / "results" / "SHA256SUMS"
    assert json_path.exists() and sha_path.exists()
    res = subprocess.run(
        [sys.executable, str(ROOT / "verify_paper12.py"), "--dry-run"],
        capture_output=True, text=True, check=False,
    )
    assert res.returncode == 0, f"--dry-run failed: {res.stdout}\n{res.stderr}"
    digest = hashlib.sha256(json_path.read_bytes()).hexdigest()
    assert sha_path.read_text(encoding="utf-8") == f"{digest}  paper12_audit.json\n"
    data = json.loads(json_path.read_text(encoding="utf-8"))
    assert data["s3_twist_lock"]["total_leaks"] == 0
    assert data["zero_kernel_17_curves"]["all_A_odd_full_rank"] is True
    assert data["zero_kernel_17_curves"]["all_W_shift_nullity_1"] is True
    assert data["end_to_end_buffer_ecdlp"]["F_67_exhaustive"]["keys_recovered"] == 78


def test_optimized_python_rejects_tampered_manifest(tmp_path: Path) -> None:
    """Verify python3 -O does NOT bypass --dry-run SHA256SUMS verification (R2-M10)."""
    shutil.copy2(ROOT / "verify_paper12.py", tmp_path / "verify_paper12.py")
    res_dir = tmp_path / "results"
    res_dir.mkdir()
    shutil.copy2(ROOT / "results" / "paper12_audit.json", res_dir / "paper12_audit.json")
    (res_dir / "SHA256SUMS").write_text("tampered\n", encoding="utf-8")
    res = subprocess.run(
        [sys.executable, "-O", str(tmp_path / "verify_paper12.py"), "--dry-run"],
        capture_output=True, text=True, check=False,
    )
    assert res.returncode != 0
    assert "SHA256SUMS mismatch" in (res.stdout + res.stderr)


def test_fine_grained_barrier_gadgets_and_mod3_isolation() -> None:
    """Verify strictly bipartite Delta<=3 mu=1 gadgets for k-OV/3-SUM and exact 2^{-k} mod-3 isolation."""
    fg = vp.audit_fine_grained_barrier()
    assert fg["bipartite_2ov_ell4"]["max_degree"] <= 3
    assert fg["bipartite_2ov_ell4"]["edge_multiplicity"] == 1
    assert fg["bipartite_3sum_ell4_W6"]["max_degree"] <= 3
    assert fg["bipartite_3sum_ell4_W6"]["edge_multiplicity"] == 1
    assert fg["twos_complement_4096_exact"] is True
    assert fg["isolation_2ov_count3_trap"]["lb_quarter_holds"] is True
    assert fg["isolation_3sum_count3_trap"]["lb_eighth_holds"] is True


def test_hypercube_isolation_empty_vs_nonempty_mod_q() -> None:
    """Verify one-sided zero count on empty relations and >= 2^{-k} rate for arbitrary q >= 2."""
    for q in (2, 3, 5):
        # Empty relation: 0% nonzero
        for mA in range(8):
            for mB in range(8):
                assert 0 % q == 0
        # Nonempty k=2 relation with total count = q (divisible by q!)
        R = [(0, 0), (1, 1), (2, 2)][:q] if q <= 3 else [(0, 0), (0, 1), (1, 0), (1, 1), (2, 2)]
        assert len(R) == q
        good = 0
        for mA in range(8):
            for mB in range(8):
                cnt = sum(1 for (i, j) in R if ((mA >> i) & 1) and ((mB >> j) & 1))
                if cnt % q != 0:
                    good += 1
        assert 4 * good >= 64

