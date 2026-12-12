#!/usr/bin/env python3
"""Certified audit for v2.4.0:
1. Direct complex-analytic cross-check of eval_j_neg3_euclidean on composite/inert moduli;
2. Exhaustive base-case certification for Theorem 3.9 (Global Extremality & Strict Uniqueness):
   ALL 752 canonical Eisenstein moduli with gcd(c, 6) = 1 and 1 < N(c) <= 2500 (875,772 pairs),
   with strict 19/25 Voronoi-shrinkage assertions enabled at every single step;
3. Complete 9-curve prime-order E_7(F_p) census through n = 64,879 (109,638 labels, max_steps <= log2 n);
4. 256-bit secp256k1 exact evaluation (10,000 random keys + 200 involution checks + 22 adversarial keys);
5. Lucky-key 2D Eisenstein rational-ratio shortcut benchmark (28b, 32b, 36b, 40b synthetic E_7(F_p) curves).

Outputs: ecdlp_barriers_package/results/frontier_euclidean_extremality_audit.json
"""
from __future__ import annotations

import cmath
import json
import math
import os
import random
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

import sympy as sp

from ecdlp_barriers.arithmetic import ec_add_fp, ec_mul_fp, eisenstein_mul, eisenstein_norm
from ecdlp_barriers.reciprocity import (
    _EISENSTEIN_UNITS,
    _eps_mod_2theta,
    _ez_add,
    _ez_conj,
    _ez_is_even,
    _ez_sub,
    eisenstein_gcd,
    eval_j_neg3_euclidean,
    eval_j_plus_euclidean,
    j2_closed_form_eisenstein,
    solve_eisenstein_rational_ratio_2d,
)


def _egcd(a: int, b: int) -> tuple[int, int, int]:
    if b == 0:
        return a, 1, 0
    g, x1, y1 = _egcd(b, a % b)
    return g, y1, x1 - (a // b) * y1


def audit_composite_analytic() -> dict:
    tau = complex(0.5, math.sqrt(3.0) / 2.0)
    q_nom = cmath.exp(1j * math.pi * tau)
    w_c = tau - 1.0
    U1 = (1.0 + tau) / 3.0

    def red(z: complex) -> complex:
        y = z.imag / tau.imag
        x = z.real - y * tau.real
        x -= math.floor(x + 1e-11)
        y -= math.floor(y + 1e-11)
        return x + y * tau

    def fU(z: complex) -> complex:
        z = red(z)

        def L(t: complex) -> complex:
            s = 0j
            ds = 0j
            for n in range(10):
                cc = ((-1) ** n) * (q_nom ** (n * (n + 1)))
                k = (2 * n + 1) * math.pi
                s += cc * cmath.sin(k * t)
                ds += cc * k * cmath.cos(k * t)
            return ds / s

        return 0.5 * (L(z + U1) + L(z - U1)) - L(z)

    def to_c(x: tuple[int, int]) -> complex:
        return x[0] + x[1] * w_c

    def ker_points(c: tuple[int, int]) -> list[complex]:
        nc = eisenstein_norm(c)
        cc = to_c(c)
        pts: set[tuple[int, int]] = set()
        res: list[complex] = []
        bound = math.isqrt(nc) + 4
        for m in range(-bound, bound + 1):
            for n_i in range(-bound, bound + 1):
                z = red((m + n_i * tau) / cc)
                key = (round(z.real * 1e7), round(z.imag * 1e7))
                if key not in pts:
                    pts.add(key)
                    res.append(z)
        assert len(res) == nc
        return res

    def J_analytic(a: tuple[int, int], c: tuple[int, int]) -> complex:
        ac, cc = to_c(a), to_c(c)
        aU = ac * U1
        s = 0j
        for P in ker_points(c):
            if abs(P) < 1e-9:
                continue
            s += fU(ac * P) / fU(P) - 0.5 * fU(ac * P + aU) / fU(P + U1) - 0.5 * fU(ac * P - aU) / fU(P - U1)
        return s / (3.0 * 1j * math.sqrt(3.0) * cc)

    comp_tests = [
        ((5, 0), [(2, 0), (4, 0), (2, 3), (1, 3), (3, 1), (-1, 0), (-2, 0)]),
        ((7, 0), [(2, 0), (4, 0), (3, 1), (5, 2), (1, 3)]),
        (eisenstein_mul((2, 3), (2, 3)), [(2, 0), (4, 0), (5, 2), (1, 3), (3, 1)]),
        ((5, 2), [(2, 0), (4, 0), (3, 1), (2, 3)]),
        ((11, 0), [(2, 0), (4, 0), (5, 2), (3, 1), (7, 3)]),
    ]
    checked = 0
    max_err = 0.0
    for c, a_list in comp_tests:
        for a in a_list:
            if (a[0] + a[1]) % 3 == 0 or eisenstein_norm(eisenstein_gcd(a, c)) != 1:
                continue
            je, _, _ = eval_j_neg3_euclidean(a, c, verify_shrinkage=True)
            ja = J_analytic(a, c)
            err = abs(to_c(je) - ja)
            max_err = max(max_err, err)
            assert err < 1e-11, f"analytic mismatch a={a}, c={c}: {je} vs {ja}"
            checked += 1
    return dict(checked=checked, max_err=max_err)


def audit_exhaustive_base_case(max_norm: int = 2500) -> dict:
    t0 = time.perf_counter()
    moduli: list[tuple[int, tuple[int, int]]] = []
    B = int(math.sqrt(4.0 * max_norm / 3.0)) + 2
    for x in range(-B, B + 1):
        for y in range(-B, B + 1):
            c = (x, y)
            nc = eisenstein_norm(c)
            if 1 < nc <= max_norm and not _ez_is_even(c) and (x + y) % 3 != 0:
                if _eps_mod_2theta(c) == (1, 0):
                    moduli.append((nc, c))
    moduli.sort()

    viol_bound = 0
    viol_exact = 0
    tie_moduli: set[int] = set()
    tie_count = 0
    total_pairs = 0
    max_steps_overall = 0

    for nc, c in moduli:
        ec = (1, 0)
        exact_max_norm = eisenstein_norm(_ez_sub(c, ec)) // 12
        assert exact_max_norm == eisenstein_norm(j2_closed_form_eisenstein(c))
        c0, c1 = c
        g2, u2, v2 = _egcd(c1, c0 - c1)
        if g2 < 0:
            g2, u2, v2 = -g2, -u2, -v2
        d = nc // g2
        s_x = u2 * c0 - v2 * c1
        ext_set: set[tuple[int, int]] = set()
        for u in ((1, 0), (0, 1), (-1, -1)):
            for mult in ((-1, 0), (-2, 0)):
                val = eisenstein_mul(mult, u)
                q_y, ry = divmod(val[1], g2)
                rx = (val[0] - q_y * s_x) % d
                ext_set.add((rx, ry))
        for rx in range(d):
            for ry in range(g2):
                r = (rx, ry)
                if eisenstein_norm(eisenstein_gcd(r, c)) != 1:
                    continue
                total_pairs += 1
                rm3 = (rx + ry) % 3
                a = r if rm3 == 1 else (_ez_add(r, c) if rm3 == 0 else _ez_sub(r, c))
                J, steps, _ = eval_j_neg3_euclidean(a, c, verify_shrinkage=True)
                if steps > max_steps_overall:
                    max_steps_overall = steps
                nj = eisenstein_norm(J)
                if 12 * nj > (math.sqrt(nc) + 1.0) ** 2 + 1e-9:
                    viol_bound += 1
                if nj > exact_max_norm:
                    viol_exact += 1
                elif nj == exact_max_norm and r not in ext_set:
                    tie_count += 1
                    tie_moduli.add(nc)

    assert viol_bound == 0 and viol_exact == 0
    assert sorted(tie_moduli) == [19]
    return dict(
        max_norm=max_norm,
        canonical_moduli_count=len(moduli),
        total_coprime_pairs=total_pairs,
        violations_weak_bound=viol_bound,
        violations_exact_j2_bound=viol_exact,
        non_unique_tie_count=tie_count,
        non_unique_tie_norms=sorted(tie_moduli),
        max_steps_overall=max_steps_overall,
        elapsed_s=round(time.perf_counter() - t0, 2),
    )


def audit_nine_prime_curves() -> dict:
    curves = [
        (43, 31, (6, 1)),
        (67, 79, (-3, 7)),
        (163, 139, (13, 3)),
        (211, 199, (13, 15)),
        (823, 829, (13, 33)),
        (2143, 2089, (48, 43)),
        (8467, 8563, (-3, 91)),
        (32503, 32839, (-130, 77)),
        (65167, 64879, (265, 243)),
    ]
    rows = []
    tot_labels = 0
    for p, n, c in curves:
        assert eisenstein_norm(c) == n
        exact_max_norm = eisenstein_norm(j2_closed_form_eisenstein(c))
        max_s = 0
        sum_s = 0
        max_nj = 0
        t0 = time.perf_counter()
        for k in range(1, n):
            J, s, _ = eval_j_plus_euclidean(k, c, verify_shrinkage=True)
            nj = eisenstein_norm(J)
            if s > max_s:
                max_s = s
            sum_s += s
            if nj > max_nj:
                max_nj = nj
        assert max_nj == exact_max_norm
        assert max_s <= math.ceil(math.log2(n))
        tot_labels += n - 1
        rows.append(
            dict(
                p=p,
                n=n,
                alpha=list(c),
                labels=n - 1,
                max_steps=max_s,
                avg_steps=round(sum_s / (n - 1), 2),
                steps_over_log2=round(max_s / math.log2(n), 3),
                exact_extremum_match=True,
                elapsed_s=round(time.perf_counter() - t0, 3),
            )
        )
    return dict(total_labels=tot_labels, curves=rows)


def audit_secp256k1_256bit(n_random: int = 10000, n_inv_check: int = 200) -> dict:
    n_secp = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
    lam = 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72
    assert (lam * lam + lam + 1) % n_secp == 0
    alpha = eisenstein_gcd((n_secp, 0), (lam, -1))
    assert eisenstein_norm(alpha) == n_secp
    j2 = j2_closed_form_eisenstein(alpha)
    exact_max_norm = eisenstein_norm(j2)

    # Involution phase delta_alpha == eps_alpha^-2 == alpha mod 2 in mu_3
    J_m1, _, _ = eval_j_plus_euclidean(n_secp - 1, alpha, verify_shrinkage=True)
    J_m2, _, _ = eval_j_plus_euclidean(n_secp - 2, alpha, verify_shrinkage=True)
    delta_alpha = next(u for u in _EISENSTEIN_UNITS if eisenstein_mul(u, _ez_conj(J_m2)) == J_m1)
    assert eisenstein_norm(J_m1) == exact_max_norm and eisenstein_norm(J_m2) == exact_max_norm

    rng = random.Random(20260412)
    t0 = time.perf_counter()
    max_s = 0
    max_d = 0
    sum_s = 0
    max_nj = 0
    inv_ok = 0
    for i in range(n_random):
        k = rng.randrange(1, n_secp)
        J, s, d = eval_j_plus_euclidean(k, alpha, verify_shrinkage=True)
        nj = eisenstein_norm(J)
        assert nj <= exact_max_norm
        if s > max_s:
            max_s = s
        if d > max_d:
            max_d = d
        sum_s += s
        if nj > max_nj:
            max_nj = nj
        if i < n_inv_check:
            k_dual = (2 * pow(k, -1, n_secp)) % n_secp
            J_dual, _, _ = eval_j_plus_euclidean(k_dual, alpha, verify_shrinkage=True)
            assert eisenstein_mul(delta_alpha, _ez_conj(J_dual)) == J
            inv_ok += 1
    dt = time.perf_counter() - t0

    inv2 = (n_secp + 1) // 2
    inv3 = pow(3, -1, n_secp)
    adv_defs = [
        ("1", 1),
        ("-1", n_secp - 1),
        ("2", 2),
        ("-2", n_secp - 2),
        ("3", 3),
        ("-3", n_secp - 3),
        ("4", 4),
        ("-4", n_secp - 4),
        ("5", 5),
        ("-5", n_secp - 5),
        ("6", 6),
        ("-6", n_secp - 6),
        ("2^-1", inv2),
        ("-2^-1", n_secp - inv2),
        ("3^-1", inv3),
        ("-3^-1", n_secp - inv3),
        ("lam", lam),
        ("-lam", n_secp - lam),
        ("-lam/2", (n_secp - lam * inv2) % n_secp),
        ("1-lam (theta)", (1 - lam) % n_secp),
        ("lam-1 (-theta)", (lam - 1) % n_secp),
        ("2*theta^-1", (2 * pow(1 - lam, -1, n_secp)) % n_secp),
    ]
    adv_rows = []
    bound = 1.0 / (2.0 * math.sqrt(3.0))
    for label, k in adv_defs:
        J, s, d = eval_j_plus_euclidean(k, alpha, verify_shrinkage=True)
        nj = eisenstein_norm(J)
        assert nj <= exact_max_norm
        k_dual = (2 * pow(k, -1, n_secp)) % n_secp
        J_dual, _, _ = eval_j_plus_euclidean(k_dual, alpha, verify_shrinkage=True)
        assert eisenstein_mul(delta_alpha, _ez_conj(J_dual)) == J
        ratio = math.sqrt(nj / n_secp)
        adv_rows.append(
            dict(
                label=label,
                steps=s,
                diag_steps=d,
                ratio_sqrt_n=round(ratio, 12),
                ratio_over_ceiling=round(ratio / bound, 12),
                involution_exact=True,
            )
        )

    return dict(
        alpha=[str(alpha[0]), str(alpha[1])],
        delta_alpha=list(delta_alpha),
        n_random=n_random,
        elapsed_s=round(dt, 3),
        us_per_key=round(dt * 1e6 / n_random, 1),
        avg_steps=round(sum_s / n_random, 2),
        max_steps=max_s,
        max_diag_steps=max_d,
        involution_checked=inv_ok,
        max_random_J_over_sqrt_n=float(f"{math.sqrt(max_nj / n_secp):.4e}"),
        adversarial_keys=adv_rows,
    )


def _find_synthetic_e7_curve(bits: int) -> tuple[int, int, tuple[int, int], int, int]:
    p = int(sp.nextprime(1 << bits))
    while True:
        if p % 12 == 7:
            r = pow(-3, (p + 1) // 4, p)
            if (r * r + 3) % p == 0:
                if (r & 1) == 0:
                    r = p - r
                a, b = 2 * p, r
                lim = math.isqrt(4 * p)
                while b > lim:
                    a, b = b, a % b
                rem = 4 * p - b * b
                if rem % 3 == 0:
                    c2 = rem // 3
                    c = math.isqrt(c2)
                    if c * c == c2:
                        traces = [b, -b, (b + 3 * c) // 2, (b - 3 * c) // 2, (-b + 3 * c) // 2, (-b - 3 * c) // 2]
                        P0 = None
                        for x in range(1, 50):
                            rhs = (x * x * x + 7) % p
                            y = pow(rhs, (p + 1) // 4, p)
                            if (y * y) % p == rhs:
                                P0 = (x, y)
                                break
                        assert P0 is not None
                        for t in traces:
                            n = p + 1 - t
                            if sp.isprime(n) and ec_mul_fp(n, P0, 0, p) is None:
                                g = 2
                                while pow(g, (p - 1) // 3, p) == 1:
                                    g += 1
                                beta = pow(g, (p - 1) // 3, p)
                                psiP = ((beta * P0[0]) % p, P0[1])
                                g2 = 2
                                while pow(g2, (n - 1) // 3, n) == 1:
                                    g2 += 1
                                l1 = pow(g2, (n - 1) // 3, n)
                                l2 = (n - 1 - l1) % n
                                lam = l1 if ec_mul_fp(l1, P0, 0, p) == psiP else l2
                                assert ec_mul_fp(lam, P0, 0, p) == psiP
                                return p, n, P0, beta, lam
        p = int(sp.nextprime(p))


def audit_lucky_2d_ratio_shortcuts() -> dict:
    configs = [(28, 256, 20), (32, 512, 20), (36, 1024, 20), (40, 2048, 20)]
    rows = []
    for bits, B, n_trials in configs:
        p, n, G, beta, lam = _find_synthetic_e7_curve(bits)
        # Canonical 60-deg sector elements
        max_a = math.isqrt(B)
        sector_u = [
            (a + b, b)
            for b in range(0, max_a + 1)
            for a in range(1, max_a + 1)
            if a * a + a * b + b * b <= B
        ]
        rng = random.Random(2026 + bits)
        solved = 0
        sum_lookup = 0
        build_ops_ref = 0
        max_cf_list = []
        for _ in range(n_trials):
            while True:
                u = rng.choice(sector_u)
                v = rng.choice(sector_u)
                eta = rng.choice(_EISENSTEIN_UNITS)
                u_full = eisenstein_mul(eta, u)
                if eisenstein_norm(eisenstein_gcd(u_full, v)) == 1 and eisenstein_norm(v) > 1:
                    break
            u_int = (u_full[0] + u_full[1] * lam) % n
            v_int = (v[0] + v[1] * lam) % n
            k_true = (u_int * pow(v_int, -1, n)) % n
            R = ec_mul_fp(k_true, G, 0, p)
            assert R is not None
            # 1D CF max partial quotient of k_true / n
            aa, bb = k_true, n
            mq = 0
            while aa > 0:
                q_cf = bb // aa
                if q_cf > mq:
                    mq = q_cf
                bb, aa = aa, bb % aa
            max_cf_list.append(mq)

            k_rec, b_ops, l_ops = solve_eisenstein_rational_ratio_2d(R, G, p, n, beta, lam, B)
            assert k_rec == k_true
            solved += 1
            build_ops_ref = b_ops
            sum_lookup += l_ops
        avg_lookup = sum_lookup / n_trials
        total_ops = build_ops_ref + avg_lookup
        mu6_rho_ops = math.sqrt(math.pi * n / 12.0)
        rows.append(
            dict(
                bits=bits,
                p=p,
                n=n,
                B=B,
                table_size=len(sector_u),
                estimated_keyspace=int(1.706 * B * B),
                trials_solved=solved,
                trials_total=n_trials,
                build_ops=build_ops_ref,
                avg_lookup_ops=round(avg_lookup, 1),
                total_ops=round(total_ops, 1),
                speedup_vs_mu6_rho=round(mu6_rho_ops / total_ops, 1),
                median_1d_cf_max_q=sorted(max_cf_list)[n_trials // 2],
            )
        )
    return dict(total_solved=sum(r["trials_solved"] for r in rows), curves=rows)


def main() -> None:
    t0 = time.perf_counter()
    print("[1/5] Auditing composite & inert moduli against complex-analytic definition...")
    comp = audit_composite_analytic()
    print(f"      {comp['checked']}/{comp['checked']} exact (max_err={comp['max_err']:.2e})")

    print("[2/5] Exhaustively certifying base case 1 < N(c) <= 2500 (Theorem 3.9)...")
    base = audit_exhaustive_base_case(2500)
    print(
        f"      {base['total_coprime_pairs']} pairs across {base['canonical_moduli_count']} moduli in {base['elapsed_s']}s: "
        f"viol={base['violations_exact_j2_bound']}, ties={base['non_unique_tie_norms']}, max_steps={base['max_steps_overall']}"
    )

    print("[3/5] Auditing all 109,638 prime-order labels (n = 31 .. 64,879)...")
    nine = audit_nine_prime_curves()
    print(f"      {nine['total_labels']} labels verified (max_steps <= ceil(log2 n) at every curve)")

    print("[4/5] Auditing 256-bit secp256k1 exact evaluation & Theorem 3.6 involution...")
    secp = audit_secp256k1_256bit(n_random=10000, n_inv_check=200)
    print(
        f"      10,000 keys in {secp['elapsed_s']}s ({secp['us_per_key']} us/key), "
        f"avg_steps={secp['avg_steps']}, max_steps={secp['max_steps']}, inv={secp['involution_checked']}/200"
    )

    print("[5/5] Benchmarking 2D Eisenstein rational-ratio lucky-key shortcuts (28b..40b)...")
    lucky = audit_lucky_2d_ratio_shortcuts()
    print(f"      {lucky['total_solved']}/80 exact recoveries, 40b speedup={lucky['curves'][-1]['speedup_vs_mu6_rho']}x")

    payload = dict(
        version="2.4.0",
        composite_analytic_audit=comp,
        exhaustive_base_case_le_2500=base,
        nine_prime_curves_census=nine,
        secp256k1_256bit_audit=secp,
        lucky_2d_eisenstein_ratio_benchmark=lucky,
        total_elapsed_s=round(time.perf_counter() - t0, 2),
    )
    out_path = ROOT / "results" / "frontier_euclidean_extremality_audit.json"
    out_path.write_text(json.dumps(payload, indent=2) + "\n")
    print(f"Wrote {out_path} ({payload['total_elapsed_s']}s total)")


if __name__ == "__main__":
    main()
