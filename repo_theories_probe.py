#!/usr/bin/env python3
"""Direct empirical verification of the two remaining repository hypotheses:
1. walk_repeat comparison-bit streams 1[x(kG) > x(G)] & gap CV vs IID Markov overlap theory.
2. mod-q reduced-field generator mapping from alternate-curves-and-reduced-generator.json.
"""

from __future__ import annotations

import json
import math
import random
import sys
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / '.pylibs'))

import sympy as sp
from toy_ecdlp_benchmark import CountingCurve, get_curve_suite, verify_curve_certificate


def iid_word_moments(word: str, q_prob: float) -> tuple[float, float, list[int]]:
    def prob(s: str) -> float:
        return math.prod(q_prob if ch == '1' else (1.0 - q_prob) for ch in s)

    m = len(word)
    pi = prob(word)
    overlaps = [t for t in range(1, m) if word[t:] == word[:-t]]
    ov_sum = sum(prob(word[-t:]) for t in overlaps)
    cv = math.sqrt(max(0.0, 1.0 + 2.0 * ov_sum - (2 * m - 1) * pi))
    return 1.0 / pi, cv, overlaps


def run_walk_repeat_probe() -> dict:
    print('=== PROBE A: walk_repeat COMPARISON STREAM 1[x(kG) > x(G)] GAP CV vs IID THEORY ===', flush=True)
    by_name = {c['name']: c for c in get_curve_suite()}
    rows = []
    for name, L, g_shift in [('b14_p8467_secp', 7, 1337), ('b20_p1046047_secp', 11, 123457)]:
        spec = by_name[name]
        p, n, G0 = spec['p'], spec['n'], spec['G']
        c = CountingCurve(p, 0, 7)
        # Use a generic mid-field generator G = g_shift * G0 (like real secp256k1 Gx ~ 0.475*p)
        G = c.mul(g_shift, G0)
        gx = G[0]
        bits = ['0'] * (n - 1)
        cur = None
        ones = 0
        for k in range(1, n):
            cur = c.add(cur, G)
            if cur[0] > gx:
                bits[k - 1] = '1'
                ones += 1
        stream = ''.join(bits)
        q_emp = ones / len(stream)
        q_theo = (p - 1 - gx) / p  # matches word_gap_iid_theory.py!
        # Find top frequent L-bit words and the G-prefix L-bit word
        pos_map: dict[str, list[int]] = defaultdict(list)
        for idx in range(len(stream) - L + 1):
            w = stream[idx:idx + L]
            pos_map[w].append(idx)
        g_word = stream[:L]
        # Top non-degenerate word with >= 40 occurrences and lowest CV among frequent words
        cand_words = [(w, ps) for w, ps in pos_map.items() if len(ps) >= 40]
        tested = []
        best_cv_emp = 999.0
        best_word = None
        min_hits = 20
        cand_words = [(w, ps) for w, ps in pos_map.items() if len(ps) >= min_hits]
        if not cand_words:
            cand_words = sorted(pos_map.items(), key=lambda kv: -len(kv[1]))[:50]
        # Compare empirical CV distribution of all frequent words against IID prediction + G_word
        emp_cvs, iid_cvs = [], []
        for w, ps in cand_words:
            if len(ps) < 2:
                continue
            gaps = [b - a for a, b in zip(ps, ps[1:])]
            mean_g = sum(gaps) / len(gaps)
            sd_g = math.sqrt(sum((g - mean_g) ** 2 for g in gaps) / len(gaps))
            cv_emp = sd_g / mean_g
            mean_iid, cv_iid, _ = iid_word_moments(w, q_emp)
            emp_cvs.append(cv_emp); iid_cvs.append(cv_iid)
            if cv_emp < best_cv_emp:
                best_cv_emp = cv_emp
                best_word = (w, ps, mean_g, cv_emp, mean_iid, cv_iid)
            tested.append((cv_emp, cv_iid))

        g_ps = pos_map[g_word]
        g_gaps = [b - a for a, b in zip(g_ps, g_ps[1:])]
        g_mean_e = sum(g_gaps) / len(g_gaps) if len(g_gaps) >= 2 else 0.0
        g_sd_e = math.sqrt(sum((g - g_mean_e) ** 2 for g in g_gaps) / len(g_gaps)) if len(g_gaps) >= 2 else 0.0
        g_cv_e = (g_sd_e / g_mean_e) if g_mean_e > 0 else 0.0
        g_mean_t, g_cv_t, _ = iid_word_moments(g_word, q_emp)

        # Compare against matched IID Bernoulli bitstring control of identical length & q_emp!
        rng_iid = random.Random(1000 + p)
        iid_stream = ''.join('1' if rng_iid.random() < q_emp else '0' for _ in range(len(stream)))
        iid_pos_map: dict[str, list[int]] = defaultdict(list)
        for idx in range(len(iid_stream) - L + 1):
            iid_pos_map[iid_stream[idx:idx + L]].append(idx)
        iid_cand = [(w, ps) for w, ps in iid_pos_map.items() if len(ps) >= min_hits]
        if not iid_cand:
            iid_cand = sorted(iid_pos_map.items(), key=lambda kv: -len(kv[1]))[:50]
        iid_min_cv = 999.0
        for _, ps in iid_cand:
            if len(ps) < 2:
                continue
            gaps = [b - a for a, b in zip(ps, ps[1:])]
            mg = sum(gaps) / len(gaps)
            sdg = math.sqrt(sum((g - mg) ** 2 for g in gaps) / len(gaps))
            iid_min_cv = min(iid_min_cv, sdg / mg)

        w0, ps0, m0, cve0, m0t, cvt0 = best_word
        deltas0 = [b - a for a, b in zip(ps0, ps0[1:])]
        min_delta_frac = min(deltas0) / n

        print(
            f"  {name:18s} L={L:2d} q={q_emp:.4f} | G_word({len(g_ps)} hits): emp_CV={g_cv_e:.4f} vs IID_CV={g_cv_t:.4f} "
            f"| post-hoc min_CV: real={cve0:.4f} ({len(cand_words)} words) vs matched_IID_null={iid_min_cv:.4f} ({len(iid_cand)} words)",
            flush=True,
        )
        rows.append({
            'curve': name, 'p': p, 'n': n, 'word_len': L,
            'emp_P1': round(q_emp, 5), 'theo_P1': round(q_theo, 5),
            'g_prefix_hits': len(g_ps), 'g_prefix_emp_CV': round(g_cv_e, 4), 'g_prefix_IID_CV': round(g_cv_t, 4),
            'num_freq_words_ge20': len(cand_words),
            'lowest_cv_word': w0, 'lowest_cv_hits': len(ps0),
            'lowest_cv_emp': round(cve0, 4), 'lowest_cv_IID': round(cvt0, 4),
            'matched_iid_null_min_cv': round(iid_min_cv, 4),
            'min_delta_over_n': round(min_delta_frac, 6),
        })
    return {'curves': rows}


def run_mod_q_reduction_probe() -> dict:
    print('\n=== PROBE B: REDUCED-FIELD GENERATOR MAP (mod p -> mod q | yG^2-xG^3-b) ===', flush=True)
    # Scan nearby multiples of G0 on b40 to find a mid-field G whose K=(yG^2-xG^3-7)//p has small prime factors (13 <= q <= 200)
    p = 1099511622367
    n = 1099513423039
    G0 = (1, 999228730009)
    verify_curve_certificate({'name': 'b40', 'bits': 40, 'p': p, 'a': 0, 'b': 7, 'n': n, 'G': G0})
    c_big = CountingCurve(p, 0, 7)
    G = None
    cand_qs = []
    cur_g = c_big.mul(314159000, G0)
    for _ in range(40):
        cur_g = c_big.add(cur_g, G0)
        val = cur_g[1] ** 2 - cur_g[0] ** 3 - 7
        K = val // p
        qs = [q for q in [19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199] if K % q == 0]
        if len(qs) >= 2:
            G = cur_g
            cand_qs = qs
            break
    if not cand_qs:
        G = c_big.mul(314159265, G0)
        cand_qs = sorted(q for q in sp.factorint(abs((G[1] ** 2 - G[0] ** 3 - 7) // p)) if 7 < q < 200000 and q != p)
    ks = [rng.randrange(1, n) for _ in range(5000)] if False else None
    rng = random.Random(2026)
    ks = [rng.randrange(1, n) for _ in range(5000)]
    Rs = [c_big.mul(k, G) for k in ks]
    print(f"  Using mid-field G={G}, small q factors={cand_qs}", flush=True)

    q_rows = []
    for q in cand_qs[:4]:
        c_q = CountingCurve(q, 0, 7)
        Gq = (G[0] % q, G[1] % q)
        assert c_q.is_on_curve(Gq)
        dlog_q = {}
        cur = None
        for j in range(1, q + 2 * math.isqrt(q) + 5):
            cur = c_q.add(cur, Gq)
            if cur is None:
                ord_q = j
                break
            dlog_q[cur] = j
        on_curve = 0
        in_subgrp = 0
        exact_k_mod_ordq_match = 0
        for k, (rx, ry) in zip(ks, Rs):
            Rq = (rx % q, ry % q)
            if c_q.is_on_curve(Rq):
                on_curve += 1
                if Rq in dlog_q:
                    in_subgrp += 1
                    if dlog_q[Rq] == (k % ord_q):
                        exact_k_mod_ordq_match += 1
        exp_match = (in_subgrp / ord_q) if ord_q > 0 else 0.0
        print(
            f"  q={q:6d} ord(Gq)={ord_q:5d} | R_mod_q on E(Fq)={on_curve}/{len(ks)} ({on_curve/len(ks):.4f}, chance~{1.0/q:.4f}) "
            f"| in <Gq>={in_subgrp} | exact (j == k mod ord_q)={exact_k_mod_ordq_match}/{in_subgrp} (chance~{1.0/ord_q:.4f})",
            flush=True,
        )
        q_rows.append({
            'q': int(q), 'ord_Gq': int(ord_q),
            'samples': len(ks),
            'on_curve_mod_q': on_curve,
            'on_curve_frac': round(on_curve / len(ks), 4),
            'in_subgroup_Gq': in_subgrp,
            'exact_congruence_matches': exact_k_mod_ordq_match,
            'expected_chance_matches': round(exp_match, 2),
        })
    return {'p_big': p, 'K_prime_factors': [int(k) for k in cand_qs], 'reduced_primes': q_rows}


def main():
    summary = {
        'walk_repeat_probe': run_walk_repeat_probe(),
        'mod_q_reduction_probe': run_mod_q_reduction_probe(),
    }
    out = ROOT / 'repo_theories_probe_results.json'
    out.write_text(json.dumps(summary, indent=2))
    print(f'\nSaved to {out}', flush=True)


if __name__ == '__main__':
    main()
