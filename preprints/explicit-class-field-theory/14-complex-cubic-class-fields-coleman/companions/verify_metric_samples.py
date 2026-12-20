"""Finite certificates for partial metric recognition in the -31 tower.

Run in Paper 14 companions with python3 -B verify_metric_samples.py and
python-flint. Input tables only. The regulator indices, analytic metric error
and the additional degree-nine unit certificate are separate inputs.
"""

from pathlib import Path
from itertools import combinations
import sys
from flint import acb, arb, arb_mat, ctx, fmpz_mat

sys.path.insert(0, str(Path(__file__).resolve().parent))
from verify_metric_log_rigidity import cubic_root, spectrum
from verify_unit_determinants import (
    T3_D31, b3_D31, T9_D31, b9_D31, decompress_T27_b27,
)


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


def e_row(t, w):
    """Logs at a chosen embedding of the units in verify_metric_units.gp."""
    units = [1+t*t, w, -2+w+w*w,
             -4-2*t-3*t*t+w*(t+t*t)+w*w*(2+t*t),
             t*t+w*(2-t)-w*w*(t+t*t)]
    return [2*abs(v).log() for v in units]


def full_rows(L):
    """All nine archimedean places on M_3, first the specified three."""
    t = cubic_root()
    w = [2*(2*arb.pi()*pow(2, j, 9)/9).cos() for j in range(3)]
    C = [e_row(t, u) for u in w]
    return ([a+b for a, b in zip(C, L)]
            + [a+[-x for x in b] for a, b in zip(C, L)]
            + [e_row(-2*t.real, u)+[0]*3 for u in w])


def exclusion(d, logs, height, full=False, step=1):
    L = [[logs[(i+j) % d]/2 for i in range(d)] for j in range(d)]
    rows = full_rows(L) if full else L
    n = len(rows[0])
    # Number of measured rows, index multiplier bound, inverse norm,
    # common bound on powers and heights, short-vector exclusion.
    q, index, norm, H, lower = {
        3:  (1, 2, 1, 10**47, 10**51),
        8:  (1, 4, 2, 10**14, 6*10**18),
        9:  (1, 2, 1, 10**11, 5*10**16),
        27: (7, 176*10**25, 1, 10**5, 10**39),
    }[n]
    A = arb_mat(rows)
    inv = (A.transpose()*A).inv()*A.transpose()
    check(all(sum(abs(inv[i,j]) for j in range(len(rows))) < norm
              for i in range(n)), "left inverse")
    scale = 10**154
    rows = [rows[(step*i) % d] for i in range(q)]
    rounded = [[int((scale*x).mid().floor().unique_fmpz()) for x in row]
               for row in rows]
    check(all(abs(a-scale*x) < 1 for r, row in zip(rounded, rows)
              for a, x in zip(r, row)), "rounding")
    M = fmpz_mat([[int(i == j) for j in range(n)] +
                  [v[i] for v in rounded] for i in range(n)])
    B, U = M.lll(transform=True)
    check(abs(U.det()) == 1 and U*M == B, "same lattice")
    D = B.transpose()*(B*B.transpose()).inv()
    check(B*D == fmpz_mat([[int(i == j) for j in range(n)]
                           for i in range(n)]), "right inverse")
    check(all(lower*sum(abs(D[i,j]) for i in range(n+q)) < 1
              for j in range(n)), "short-vector exclusion")
    check(index*H*(12*d*norm*n*(1+18*height)+10) < lower, "margin")
    print(f"d={d}, rank={n}, q={q}, step={step}, minimum sup norm > {lower:.0e}")


def missing_sets(d, n):
    """Admissible sets of n+1 missing entries and the two-block option."""
    progressions = [sum(1 << ((i+j*a) % d) for j in range(7))
                    for a in (1, 2, 5) for i in range(d)] if d == 27 else []
    masks = []
    for missing in combinations(range(d), n+1):
        if any(len({j % 3**i for j in missing}) <= i for i in range(1, n)):
            continue
        masks.append(missing)
        if d == 27:
            forbidden = sum(1 << j for j in missing)
            good = [A for A in progressions if not A & forbidden]
            check(any(not A & B for A, B in combinations(good, 2)),
                  "disjoint progressions")
    check(len(masks) == {3: 3, 9: 81, 27: 16767}[d], "mask count")
    return masks


def jacobian(d, logs):
    """Enclose all derivatives on a box around the candidate."""
    rows = [[arb(1)]*d]
    m = 3
    x = [v+arb(0, arb('2e-150')) for v in logs]
    while m <= d:
        w = [acb(0, 2*arb.pi()*i/m).exp() for i in range(m)]
        vals = {b: sum(w[b*j % m]*x[j] for j in range(d))
                for b in range(m) if b % 3}
        check(all(abs(y) > 0 for y in vals.values()), "denominator")
        rows.append([sum(w[b*i % m]/vals[b] for b in vals).real
                     for i in range(d)])
        m *= 3
    n = len(rows)
    masks = missing_sets(d, n-1)
    for p, sign, shift in [(0, 0, 0), (13, 1, 8), (17, -1, 6)]:
        A = arb_mat([[(p or 1)*int(i == j)+sign*int(j == (i+shift) % d)
                       for j in range(d)] for i in range(d)])
        J = arb_mat(rows)*A.inv()
        dets = []
        for missing in masks:
            minor = arb_mat([[J[i,j] for j in missing] for i in range(n)])
            dets.append(abs(minor.det()))
        print(f"d={d}, family={p}, {len(dets)} minors, min {min(dets).str(8)}")
        check(all(val > arb('1e-15') for val in dets), "Jacobian minor")


def main():
    ctx.prec = 1344
    for d, table, height in [(3, (T3_D31, b3_D31), 1),
                             (9, (T9_D31, b9_D31), 2),
                             (27, decompress_T27_b27()[:2], 6)]:
        logs, _, _ = spectrum(d, *table)
        check(sum(abs(t) for t in logs) < 12*d*height, "height")
        exclusion(d, logs, height)
        if d == 27:
            for step in (2, 5):
                exclusion(d, logs, height, step=step)
        if d == 3:
            exclusion(d, logs, height, full=True)
        jacobian(d, logs)


if __name__ == "__main__":
    main()
