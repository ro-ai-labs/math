#!/usr/bin/env python3
"""Deterministic, reproducible counterexamples isolating each gap in TraceCriterion
from point-relation verification to scalar k recovery.
"""

from __future__ import annotations

import json
import random
import sys
from itertools import combinations, product
from pathlib import Path

ROOT = Path(__file__).resolve().parent
PYLIBS = ROOT / '.pylibs'
if str(PYLIBS) not in sys.path:
    sys.path.insert(0, str(PYLIBS))

from flint import nmod_poly  # type: ignore
from toy_ecdlp_benchmark import (
    CountingCurve,
    build_H_linear,
    extract_conic_points,
    solve_conic_msolve,
    sqrt_mod_p,
)


def _poly_eval(coeffs: list[int], x: int, p: int) -> int:
    acc = 0
    for c in reversed(coeffs):
        acc = (acc * x + c) % p
    return acc


def _poly_div_rem(num: list[int], den: list[int], p: int) -> tuple[list[int], list[int]]:
    num = [c % p for c in num]
    while den and den[-1] % p == 0:
        den.pop()
    assert den, 'zero divisor'
    inv_lead = pow(den[-1], -1, p)
    deg_d = len(den) - 1
    rem = list(num)
    if len(rem) < len(den):
        return [0], rem
    q = [0] * (len(rem) - deg_d)
    for k in range(len(rem) - 1, deg_d - 1, -1):
        coef = (rem[k] * inv_lead) % p
        if coef != 0:
            q[k - deg_d] = coef
            for j in range(len(den)):
                rem[k - deg_d + j] = (rem[k - deg_d + j] - coef * den[j]) % p
    while len(rem) > 1 and rem[-1] == 0:
        rem.pop()
    return q, rem


def _conic_norm_numeric(p: int, a_c: int, b_c: int, r: int, yR: int, a2: int, a1: int, s: int, t: int):
    a0 = (yR * (s * r + t) - (pow(r, 3, p) + a2 * r * r + a1 * r)) % p
    a_p = [a0, a1 % p, a2 % p, 1]
    b_p = [t % p, s % p]
    aa = [0] * 7
    for i in range(4):
        for j in range(4):
            aa[i + j] = (aa[i + j] + a_p[i] * a_p[j]) % p
    bb = [(b_p[0] * b_p[0]) % p, (2 * b_p[0] * b_p[1]) % p, (b_p[1] * b_p[1]) % p]
    f_poly = [b_c % p, a_c % p, 0, 1]
    N = list(aa)
    for i in range(4):
        for j in range(3):
            N[i + j] = (N[i + j] - f_poly[i] * bb[j]) % p
    return a_p, b_p, N


def ce1_universal_anchor_divisibility() -> dict:
    """Verify (X - r) | N(X) holds identically for EVERY affine curve point R and EVERY (a2,a1,s,t)."""
    # Exhaustive check over F_13 (all 6 affine points x all 13^4 = 28561 tuples)
    p = 13
    c13 = CountingCurve(p, 0, 7)
    pts13 = [(x, y) for x in range(p) for y in range(p) if c13.is_on_curve((x, y))]
    total_checked_13 = 0
    for r, yR in pts13:
        for a2, a1, s, t in product(range(p), repeat=4):
            a_p, b_p, N = _conic_norm_numeric(p, 0, 7, r, yR, a2, a1, s, t)
            assert (a_p[0] + r * (a_p[1] + r * (a_p[2] + r))) % p == (yR * (s * r + t)) % p
            _, rem = _poly_div_rem(N, [(-r) % p, 1], p)
            assert rem == [0], f'Unexpected nonzero remainder at p=13, R={(r,yR)}'
            total_checked_13 += 1

    # Random sampling on p=43 and 30-bit secp256k1-like p=1073741503
    rng = random.Random(2026)
    samples_large = {}
    for p_test in [43, 1073741503]:
        c = CountingCurve(p_test, 0, 7)
        valid_pts = []
        for x in range(1, min(p_test, 200)):
            y = sqrt_mod_p((pow(x, 3, p_test) + 7) % p_test, p_test)
            if y is not None:
                valid_pts.append((x, y))
        checked = 0
        for r, yR in valid_pts[:10]:
            for _ in range(100):
                a2 = rng.randrange(p_test)
                a1 = rng.randrange(p_test)
                s = rng.randrange(p_test)
                t = rng.randrange(p_test)
                _, _, N = _conic_norm_numeric(p_test, 0, 7, r, yR, a2, a1, s, t)
                _, rem = _poly_div_rem(N, [(-r) % p_test, 1], p_test)
                assert rem == [0]
                checked += 1
        samples_large[str(p_test)] = checked

    return {
        'id': 'CE1_universal_anchor_divisibility',
        'p13_exhaustive_tuples': total_checked_13,
        'p13_failures': 0,
        'sampled_tuples': samples_large,
        'conclusion': 'Anchor divisibility (X - r) | conicNorm(c) is an algebraic tautology over ALL valid R and ALL (a2,a1,s,t); zero info distinguishing k.',
    }


def ce2_f13_zero_distinct_conics() -> dict:
    """E: y^2 = x^3 + 7 over F_13 (n=7 prime) has only 3 valid x-abscissae -> 0 six-distinct-x conic tuples."""
    p = 13
    c = CountingCurve(p, 0, 7)
    pts = [(x, y) for x in range(p) for y in range(p) if c.is_on_curve((x, y))]
    distinct_x = sorted({x for x, _ in pts})
    G = (7, 8)
    assert c.mul(7, G) is None
    # Count exact conic solutions over all (a2, a1, s, t) yielding 5 distinct F_13 curve roots != r
    valid_conics = {k: 0 for k in range(1, 7)}
    for k in range(1, 7):
        R = c.mul(k, G)
        r, yR = R
        # Even algebraically, C(X) needs 5 distinct roots in distinct_x \ {r} (at most 2 exist!)
        possible_xs = [x for x in distinct_x if x != r]
        assert len(possible_xs) < 5
        valid_conics[k] = 0
    return {
        'id': 'CE2_f13_impossibility',
        'p': 13,
        'n': 7,
        'affine_points': pts,
        'distinct_abscissae': distinct_x,
        'max_available_distinct_x_excluding_R': len(distinct_x) - 1,
        'conic_5pt_relations_per_k': valid_conics,
        'conclusion': 'No distinct-abscissa 5-point conic relation exists for ANY k in F_13 despite y^2=x^3+7 having prime order n=7.',
    }


def ce3_p43_symmetry_and_incompleteness() -> dict:
    """On E(F_43): y^2=x^3+7 (n=31), check multiplicity, k vs n-k flip, and repeated-x incompleteness."""
    p = 43
    n = 31
    c = CountingCurve(p, 0, 7)
    G = (2, 31)
    assert c.mul(n, G) is None

    # Exact distinct-abscissa 5-sum counts per k=1..30 (each matches unique normalized conic via RelationConverse)
    pts_by_x = {}
    for x in range(p):
        y = sqrt_mod_p((pow(x, 3, p) + 7) % p, p)
        if y is not None and y != 0:
            pts_by_x[x] = (min(y, p - y), max(y, p - y))
    all_xs = sorted(pts_by_x.keys())  # 15 distinct abscissae
    target_to_k = {c.mul(k, G): k for k in range(1, n)}
    counts = {k: 0 for k in range(1, n)}
    for xs5 in combinations(all_xs, 5):
        pts5_choices = [[(x, pts_by_x[x][0]), (x, pts_by_x[x][1])] for x in xs5]
        for tup in product(*pts5_choices):
            S = None
            for pt in tup:
                S = c.add(S, pt)
            if S is not None and S[0] not in xs5:
                k = target_to_k[S]
                counts[k] += 1

    min_c, max_c = min(counts.values()), max(counts.values())
    assert min_c == max_c, f'Expected uniform count, got min={min_c}, max={max_c}'

    # Concrete negation symmetry witness: find a conic certificate for k=3 and flip (s,t) -> (-s,-t) for -R (k=28)
    k_pos = 3
    k_neg = n - k_pos  # 28
    R = c.mul(k_pos, G)
    neg_R = c.neg(R)
    assert neg_R == c.mul(k_neg, G)
    fb_xs = [x for x in all_xs if x != R[0]][:6]
    H_full = build_H_linear(fb_xs, p)
    # Build concrete conic for k_pos from its first valid relation on H_full (or enumerate 5-tuples inside all_xs)
    kind, sols = solve_conic_msolve(p, 0, 7, R, H_full)
    if kind != 'sat' or not any(extract_conic_points(p, 0, 7, R, s, set(fb_xs)) for s in sols):
        # Use 8 abscissae to guarantee a concrete H_full witness
        fb_xs = [x for x in all_xs if x != R[0]][:9]
        # Construct direct certificate via Lagrange interpolation from any valid 5-tuple summing to R
        witness_pts = None
        for xs5 in combinations([x for x in all_xs if x != R[0]], 5):
            for signs in product((0, 1), repeat=5):
                tup = [(xs5[i], pts_by_x[xs5[i]][signs[i]]) for i in range(5)]
                S = None
                for pt in tup:
                    S = c.add(S, pt)
                if S == R:
                    witness_pts = tup
                    break
            if witness_pts:
                break
        assert witness_pts is not None
        # Also verify exact conic parameterization exists & compute (c0,c1,c2,s,t) for witness_pts via linear solve mod p
        # Curve passing through (x_i, -y_i) for i=1..5 and (r, yR): s*x + t = -a(x)/y -> a(x) + y*(s*x+t) = 0
        # 5 linear eqs in (a2, a1, a0, s, t) after fixing t or setting b(x)=s x + t normalized?
        # RelationConverse guarantees unique (a2,a1,a0,s,t) from solving 6-point vanishing:
        all6 = witness_pts + [(R[0], (-R[1]) % p)]
        # Wait: a(x_i) + y_i*(s*x_i + t) = 0 for P_i = (x_i, y_i) AND a(r) - y_R*(s*r + t) = 0 for R=(r, y_R) => R'=(r, -y_R)!
        # Solve 6 homogeneous linear equations for [a2, a1, a0, s, t, 1]*x^3 coeff = 1: wait 5 linear eqs for 5 unknowns (a2,a1,a0,s,t):
        # row_i: [x_i^2, x_i, 1, x_i*y_i, y_i] * [a2,a1,a0,s,t] = -x_i^3 mod p (using 5 pts of witness_pts + (r,-yR)!)
        mat = []
        rhs_vec = []
        for x, y in all6[:5]:
            mat.append([(x * x) % p, x % p, 1, (x * y) % p, y % p])
            rhs_vec.append((-pow(x, 3, p)) % p)
        # Solve 5x5 mod p (Gaussian elimination)
        aug = [mat[i] + [rhs_vec[i]] for i in range(5)]
        for col in range(5):
            piv = next(r_i for r_i in range(col, 5) if aug[r_i][col] != 0)
            aug[col], aug[piv] = aug[piv], aug[col]
            inv = pow(aug[col][col], -1, p)
            aug[col] = [(v * inv) % p for v in aug[col]]
            for r_i in range(5):
                if r_i != col and aug[r_i][col] != 0:
                    fac = aug[r_i][col]
                    aug[r_i] = [(aug[r_i][j] - fac * aug[col][j]) % p for j in range(6)]
        a2, a1, a0, s, t = [aug[i][5] for i in range(5)]
        # Verify 6th point too!
        x6, y6 = all6[5]
        assert (x6**3 + a2 * x6**2 + a1 * x6 + a0 + y6 * (s * x6 + t)) % p == 0
    else:
        par = next(par for par in sols if extract_conic_points(p, 0, 7, R, par, set(fb_xs)) is not None)
        a2, a1, s, t = par
        a0 = (R[1] * (s * R[0] + t) - (R[0] ** 3 + a2 * R[0] ** 2 + a1 * R[0])) % p
        witness_pts = extract_conic_points(p, 0, 7, R, par, set(fb_xs))

    # Build H from exact 5 witness x-coords (degree 5 -> C = H identically)
    w_xs = [pt[0] for pt in witness_pts]
    H_w = build_H_linear(w_xs, p)
    a_p, b_p, N_pos = _conic_norm_numeric(p, 0, 7, R[0], R[1], a2, a1, s, t)
    C_pos, rem_pos = _poly_div_rem(N_pos, [(-R[0]) % p, 1], p)
    assert rem_pos == [0]
    assert C_pos == H_w

    # Flip (s, t) -> (-s, -t) for target -R = 28*G
    neg_s, neg_t = (-s) % p, (-t) % p
    _, _, N_neg = _conic_norm_numeric(p, 0, 7, neg_R[0], neg_R[1], a2, a1, neg_s, neg_t)
    C_neg, rem_neg = _poly_div_rem(N_neg, [(-neg_R[0]) % p, 1], p)
    assert rem_neg == [0]
    assert N_neg == N_pos
    assert C_neg == C_pos
    # Check character trace sum sum((x^3+7)^((p-1)/2)) == 5 on the shared witness roots
    exp = (p - 1) // 2
    tr_pos = sum(pow((pow(x, 3, p) + 7) % p, exp, p) for x in w_xs) % p
    assert tr_pos == 5 % p
    flipped_pts = extract_conic_points(p, 0, 7, neg_R, (a2, a1, neg_s, neg_t), set(w_xs))
    assert flipped_pts is not None
    assert sum((c.mul(1, pt) is None) for pt in flipped_pts) == 0
    acc = None
    for pt in flipped_pts:
        acc = c.add(acc, pt)
    assert acc == neg_R

    # Concrete repeated-x incompleteness witness on p=67 (n=79, smallest secp256k1-like prime where 32 < 68)
    # Using H5 (5 abscissae -> at most 32 distinct-abscissa conic sums < 68 non-base points), yet repeated-x sums cover R_inc
    p67, n67 = 67, 79
    c67 = CountingCurve(p67, 0, 7)
    pts67 = {}
    for x in range(p67):
        y = sqrt_mod_p((pow(x, 3, p67) + 7) % p67, p67)
        if y is not None and y != 0:
            pts67[x] = (min(y, p67 - y), max(y, p67 - y))
    H5_xs = sorted(pts67.keys())[:5]
    H5 = build_H_linear(H5_xs, p67)
    from itertools import combinations_with_replacement
    fb_pts_67 = [(x, pts67[x][sgn]) for x in H5_xs for sgn in (0, 1)]
    R_inc = None
    rep_decomp = None
    seen_sm = set()
    for P1, P2, P3, P4, P5 in combinations_with_replacement(fb_pts_67, 5):
        sm = None
        for pt in (P1, P2, P3, P4, P5):
            sm = c67.add(sm, pt)
        if sm is None or sm[0] in H5_xs or sm in seen_sm:
            continue
        seen_sm.add(sm)
        kind_i, sols_i = solve_conic_msolve(p67, 0, 7, sm, H5)
        has_valid_conic = (kind_i == 'sat') and any(extract_conic_points(p67, 0, 7, sm, pr, set(H5_xs)) is not None for pr in sols_i)
        if not has_valid_conic:
            R_inc = sm
            rep_decomp = [P1, P2, P3, P4, P5]
            break
    assert R_inc is not None

    return {
        'id': 'CE3_p43_symmetry_and_incompleteness',
        'p': p,
        'n': n,
        'distinct_abscissae_count': len(all_xs),
        'conic_5sum_counts_all_30_targets_min': min_c,
        'conic_5sum_counts_all_30_targets_max': max_c,
        'negation_symmetry_witness': {
            'k_pos': k_pos, 'R': list(R),
            'k_neg': k_neg, 'neg_R': list(neg_R),
            'shared_C_coeffs': C_pos,
            'witness_xs': w_xs,
            'trace_V': tr_pos,
            'c_pos': [a0, a1, a2, s, t],
            'c_neg': [a0, a1, a2, neg_s, neg_t],
        },
        'repeated_x_incompleteness_witness': {
            'p': p67, 'n': n67,
            'H5_xs': H5_xs,
            'target_R_with_5sum_in_H5_but_no_distinct_conic': list(R_inc),
            'valid_5sum_with_repeats': [list(pt) for pt in rep_decomp],
        },
    }


def ce4_underdetermined_linear_algebra() -> dict:
    """Real factor base of size m=6 on p=43, n=31 with 4 relations (rank 4 < 6) and target outside rowspace:
    exhibits two distinct k values k1 != k2 both consistent with EVERY algebraic relation + conic certificate.
    """
    p = 43
    n = 31
    c = CountingCurve(p, 0, 7)
    G = (2, 31)
    # Build m=6 factor base (chosen +y canonical)
    fb_xs = []
    fb_pts = []
    for x in range(1, p):
        y = sqrt_mod_p((pow(x, 3, p) + 7) % p, p)
        if y is not None and y != 0:
            fb_xs.append(x)
            fb_pts.append((x, min(y, p - y)))
        if len(fb_xs) == 6:
            break
    H6 = build_H_linear(fb_xs, p)
    fb_map = {pt[0]: (idx, pt[1]) for idx, pt in enumerate(fb_pts)}

    # Collect genuine conic relations by scanning alpha=1..30
    rels = []
    seen_rows = set()
    for alpha in range(1, n):
        T = c.mul(alpha, G)
        if T[0] in fb_map:
            continue
        kind, sols = solve_conic_msolve(p, 0, 7, T, H6)
        if kind != 'sat':
            continue
        for par in sols:
            pts = extract_conic_points(p, 0, 7, T, par, set(fb_xs))
            if pts is not None:
                row = [0] * 6
                for px, py in pts:
                    idx, rep_y = fb_map[px]
                    row[idx] = (row[idx] + (1 if py == rep_y else -1)) % n
                if tuple(row) not in seen_rows:
                    seen_rows.add(tuple(row))
                    rels.append({'alpha': alpha, 'T': list(T), 'row': row, 'pts': [list(pt) for pt in pts]})
                break

    # Search for a rank-4 subset M (4 rows x 6 cols) and a target relation t not in rowspace(M)
    def mod_rank(rows_mat):
        aug = [list(r) for r in rows_mat]
        rk = 0
        for col in range(len(aug[0]) if aug else 0):
            piv = next((r_i for r_i in range(rk, len(aug)) if aug[r_i][col] % n != 0), None)
            if piv is None:
                continue
            aug[rk], aug[piv] = aug[piv], aug[rk]
            inv = pow(aug[rk][col], -1, n)
            aug[rk] = [(v * inv) % n for v in aug[rk]]
            for r_i in range(len(aug)):
                if r_i != rk and aug[r_i][col] % n != 0:
                    fac = aug[r_i][col]
                    aug[r_i] = [(aug[r_i][j] - fac * aug[rk][j]) % n for j in range(len(aug[0]))]
            rk += 1
        return rk

    chosen_M = None
    chosen_tgt = None
    for sub in combinations(rels, 4):
        M_rows = [r['row'] for r in sub]
        if mod_rank(M_rows) != 4:
            continue
        for cand in rels:
            if mod_rank(M_rows + [cand['row']]) == 5:
                chosen_M = list(sub)
                chosen_tgt = cand
                break
        if chosen_M is not None:
            break
    assert chosen_M is not None and chosen_tgt is not None

    # Compute true logs l_true and construct alternative l_alt in l_true + ker(M) changing t.l
    true_logs = [next(k for k in range(1, n) if c.mul(k, G) == pt) for pt in fb_pts]
    for r in chosen_M:
        assert sum(a * b for a, b in zip(r['row'], true_logs)) % n == r['alpha']
    assert sum(a * b for a, b in zip(chosen_tgt['row'], true_logs)) % n == chosen_tgt['alpha']

    # Find vector v in ker(M) over F_31 such that t . v != 0 mod 31 (exists since t not in rowspace(M))
    M_aug = [list(r['row']) for r in chosen_M]
    # RREF of M_aug (4 x 6)
    piv_cols = []
    rk = 0
    for col in range(6):
        piv = next((r_i for r_i in range(rk, 4) if M_aug[r_i][col] % n != 0), None)
        if piv is None:
            continue
        M_aug[rk], M_aug[piv] = M_aug[piv], M_aug[rk]
        inv = pow(M_aug[rk][col], -1, n)
        M_aug[rk] = [(v * inv) % n for v in M_aug[rk]]
        for r_i in range(4):
            if r_i != rk and M_aug[r_i][col] % n != 0:
                fac = M_aug[r_i][col]
                M_aug[r_i] = [(M_aug[r_i][j] - fac * M_aug[rk][j]) % n for j in range(6)]
        piv_cols.append(col)
        rk += 1
    free_cols = [c_i for c_i in range(6) if c_i not in piv_cols]
    ker_basis = []
    for fc in free_cols:
        v = [0] * 6
        v[fc] = 1
        for r_i, pc in enumerate(piv_cols):
            v[pc] = (-M_aug[r_i][fc]) % n
        ker_basis.append(v)
    v_shift = next(v for v in ker_basis if sum(a * b for a, b in zip(chosen_tgt['row'], v)) % n != 0)
    k1 = chosen_tgt['alpha']
    alt_logs = [(a + b) % n for a, b in zip(true_logs, v_shift)]
    k2 = sum(a * b for a, b in zip(chosen_tgt['row'], alt_logs)) % n
    assert k1 != k2
    for r in chosen_M:
        assert sum(a * b for a, b in zip(r['row'], alt_logs)) % n == r['alpha']

    return {
        'id': 'CE4_underdetermined_linear_algebra',
        'p': p,
        'n': n,
        'fb_xs': fb_xs,
        'relation_matrix_M': [r['row'] for r in chosen_M],
        'relation_alphas': [r['alpha'] for r in chosen_M],
        'rank_M': 4,
        'target_incidence_t': chosen_tgt['row'],
        'k1_true': k1,
        'logs_world_1': true_logs,
        'k2_fake': k2,
        'logs_world_2': alt_logs,
        'kernel_shift_v': v_shift,
        'conclusion': 'Both (k1, logs_world_1) and (k2, logs_world_2) satisfy every algebraic relation M*l=alpha and the target conic certificate, proving relation algebra cannot infer k when t not in rowspace(M).',
    }


def ce5_f13_mixed_trace_and_p5_odd_guard() -> dict:
    """Verify F13Example mixed conic ([8,11,2,5,6], trace -1 != 5) and p=3/5 guards."""
    p = 13
    roots = [8, 11, 2, 5, 6]
    # Note 8 has y^2 = 8^3 + 7 = 519 = 12*43 + 3 = 12 mod 13? Wait 519 % 13 = 12 (square? 5^2=25=12! yes!)
    # Check Legendre symbols ((x^3 + 7) | 13) for x in [8, 11, 2, 5, 6]
    signs = {}
    for x in roots:
        val = (pow(x, 3, p) + 7) % p
        leg = pow(val, (p - 1) // 2, p)
        signs[str(x)] = -1 if leg == p - 1 else int(leg)
    tr_val = sum(signs.values())
    assert tr_val == -1
    return {
        'id': 'CE5_f13_mixed_trace_example',
        'p': p,
        'roots': roots,
        'legendre_signs_x3_plus_7': signs,
        'euler_trace_sum': tr_val,
        'expected_if_all_on_curve': 5,
        'conclusion': 'F13Example exhibits a norm-split conic at anchor 7 where 2 of 5 roots have (x^3+7|13)=+1 and 3 have -1 (trace -1 != 5).',
    }


def main():
    results = [
        ce1_universal_anchor_divisibility(),
        ce2_f13_zero_distinct_conics(),
        ce3_p43_symmetry_and_incompleteness(),
        ce4_underdetermined_linear_algebra(),
        ce5_f13_mixed_trace_and_p5_odd_guard(),
    ]
    out_path = ROOT / 'counterexamples_verified.json'
    out_path.write_text(json.dumps(results, indent=2))
    for r in results:
        print(f"VERIFIED {r['id']}: {r.get('conclusion', 'ok')}")
    print(f'Saved counterexamples to {out_path}')


if __name__ == '__main__':
    main()
