#!/usr/bin/env python3
"""Test-only certification of normalized conic candidates for oracle-positive corpus targets.

Solves the 6-point linear incidence system over F_p for each oracle-positive target
and independently verifies every theorem guard, polynomial norm identity, denominator
nonvanishing, signed ordinate reconstruction, factor-base membership, and curve sum.
Output is saved as test-only metadata in candidate_certificates.json.
"""
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
BUNDLE = ROOT / 'solver_research/ecc_compact_solver_bundle'
sys.path.insert(0, str(ROOT / '.pylibs'))
sys.path.insert(0, str(BUNDLE))

from flint import nmod_poly
from five_point_research.baseline.five_sum_baseline import dickson
from new_research.orbit_relation_experiment import verify_relation


def solve_linear_mod_p(matrix, rhs, p):
    """Gaussian elimination over F_p for an m x n overdetermined/square system."""
    m = len(matrix)
    n = len(matrix[0])
    aug = [[val % p for val in row] + [b % p] for row, b in zip(matrix, rhs)]
    pivot_row = 0
    for col in range(n):
        found = None
        for r in range(pivot_row, m):
            if aug[r][col] % p != 0:
                found = r
                break
        if found is None:
            raise ValueError(f'Rank deficient at column {col}')
        aug[pivot_row], aug[found] = aug[found], aug[pivot_row]
        inv = pow(aug[pivot_row][col], -1, p)
        aug[pivot_row] = [(v * inv) % p for v in aug[pivot_row]]
        for r in range(m):
            if r != pivot_row and aug[r][col] != 0:
                factor = aug[r][col]
                aug[r] = [(aug[r][c] - factor * aug[pivot_row][c]) % p for c in range(n + 1)]
        pivot_row += 1
    for r in range(n, m):
        if aug[r][n] % p != 0:
            raise ValueError('Inconsistent overdetermined system')
    return [aug[i][n] % p for i in range(n)]


def poly_mul(a, b, p):
    out = [0] * (len(a) + len(b) - 1)
    for i, av in enumerate(a):
        for j, bv in enumerate(b):
            out[i + j] = (out[i + j] + av * bv) % p
    return out


def poly_sub(a, b, p):
    n = max(len(a), len(b))
    return [((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % p for i in range(n)]


def poly_eval(coeffs, x, p):
    acc = 0
    for c in reversed(coeffs):
        acc = (acc * x + c) % p
    return acc


def poly_from_roots(roots, p):
    out = [1]
    for root in roots:
        out = poly_mul(out, [(-root) % p, 1], p)
    return out


def main():
    corpus_path = BUNDLE / 'compact_solver_research/baseline/compact_solver_corpus.json'
    corpus_bytes = corpus_path.read_bytes()
    corpus_sha256 = hashlib.sha256(corpus_bytes).hexdigest()
    corpus = json.loads(corpus_bytes)

    fixture_checks = []
    certificates = []
    discrepancies = []

    for case in corpus['cases']:
        p = case['p']
        d = case['d']
        constants = case['constants']
        raw_roots = case['raw_roots']

        # Verify H splitting, squarefreeness, and nonzero-cubic guards on fixture data.
        assert len(raw_roots) == len(set(raw_roots)) == d * len(constants)
        for x in raw_roots:
            assert dickson(x, d, p) in constants
            assert (x * x * x + 7) % p != 0
        H_poly = nmod_poly(poly_from_roots(raw_roots, p), p)
        H_roots = H_poly.roots()
        assert len(H_roots) == d * len(constants)
        assert all(int(mult) == 1 for _, mult in H_roots)
        fixture_checks.append({
            'p': p,
            'd': d,
            'constants': constants,
            'raw_root_count': len(raw_roots),
            'H_degree': d * len(constants),
            'H_splits_squarefree': True,
            'H_cubic_nonzero_all_roots': True,
        })

        for entry in case['targets']:
            if entry['expected_primary_status'] != 'sat':
                continue
            target = tuple(entry['target'])
            r, yR = target
            witness = [tuple(pt) for pt in entry['test_only_primary_witness']]
            assert len(witness) == 5

            # Build 6 signed points: anchor Q0 = -R = (r, -yR) and the 5 witness points.
            pts6 = [(r, (-yR) % p)] + witness
            xs6 = [pt[0] for pt in pts6]
            assert len(set(xs6)) == 6

            # Solve z^2 a2 + z a1 + a0 + z w s + w t = -z^3 for (a2, a1, a0, s, t).
            mat = [[(z * z) % p, z % p, 1, (z * w) % p, w % p] for z, w in pts6]
            rhs = [(-pow(z, 3, p)) % p for z, _ in pts6]
            try:
                a2, a1, a0, s, t = solve_linear_mod_p(mat, rhs, p)
            except Exception as err:
                discrepancies.append({'id': entry['id'], 'p': p, 'error': repr(err)})
                continue

            a_poly = [a0, a1, a2, 1]
            b_poly = [t, s]
            # Verify signed anchor and all 5 signed residual incidences.
            assert (poly_eval(a_poly, r, p) - yR * poly_eval(b_poly, r, p)) % p == 0
            for x, y in witness:
                assert (poly_eval(a_poly, x, p) + poly_eval(b_poly, x, p) * y) % p == 0

            # Verify full polynomial norm identity a^2 - (X^3 + 7) b^2 = (X - r) * C.
            xs5 = [x for x, _ in witness]
            C_poly = poly_from_roots(xs5, p)
            norm_lhs = poly_sub(
                poly_mul(a_poly, a_poly, p),
                poly_mul([7 % p, 0, 0, 1], poly_mul(b_poly, b_poly, p), p),
                p,
            )
            norm_rhs = poly_mul([(-r) % p, 1], C_poly, p)
            assert norm_lhs == norm_rhs

            # Verify monicity, degree 5, squarefreeness, and C(r) != 0.
            assert len(C_poly) == 6 and C_poly[5] == 1
            assert poly_eval(C_poly, r, p) != 0
            C_roots = nmod_poly(C_poly, p).roots()
            assert len(C_roots) == 5 and all(int(mult) == 1 for _, mult in C_roots)
            assert sorted(int(rt) for rt, _ in C_roots) == sorted(xs5)

            # Verify nonzero denominators and reconstructed signed ordinates.
            assert poly_eval(b_poly, r, p) != 0
            reconstructed = []
            for x, y in witness:
                den = poly_eval(b_poly, x, p)
                assert den != 0
                y_rec = (-poly_eval(a_poly, x, p) * pow(den, -1, p)) % p
                assert y_rec == y
                assert (y_rec * y_rec - (x * x * x + 7)) % p == 0
                assert dickson(x, d, p) in constants
                reconstructed.append([x, y_rec])

            # Verify original curve group sum.
            assert verify_relation([tuple(pt) for pt in reconstructed], target, p)

            # Also verify a0 formula matches anchor substitution.
            a0_check = (yR * (s * r + t) - pow(r, 3, p) - a2 * r * r - a1 * r) % p
            assert a0 == a0_check

            certificates.append({
                'id': entry['id'],
                'p': p,
                'kind': entry['kind'],
                'target': list(target),
                'parameters_a2_a1_s_t': [a2, a1, s, t],
                'a0': a0,
                'quintic_coefficients': C_poly,
                'certified_points': reconstructed,
                'checks_passed': {
                    'anchor_and_five_incidences': True,
                    'full_norm_identity': True,
                    'monic_degree5_squarefree_Cr_nonzero': True,
                    'nonzero_denominators_and_signs': True,
                    'factor_base_membership_and_group_sum': True,
                },
            })

    out = {
        'purpose': 'Test-only candidate certificates for oracle-positive corpus targets. Never supplied to solver.',
        'corpus_path': str(corpus_path.relative_to(ROOT)),
        'corpus_sha256': corpus_sha256,
        'fixture_guard_checks': fixture_checks,
        'certified_count': len(certificates),
        'discrepancies': discrepancies,
        'certificates': certificates,
    }
    dest = ROOT / 'candidate_certificates.json'
    dest.write_text(json.dumps(out, indent=2) + '\n')
    print(f'Certified {len(certificates)}/11 oracle-positive targets, discrepancies={len(discrepancies)}')


if __name__ == '__main__':
    main()
