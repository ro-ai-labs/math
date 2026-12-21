"""Recompute the split rows of Paper 07 by the two trace equations.

Use Hecke translates at level p to construct the old projection, then
the winding space at level 2p to retain only central zeros. The old
projection does not use a Manin basis of the level-p cusp space.
"""

from math import isqrt
from pathlib import Path

from flint import fmpq_mat, fmpz_mat
from sympy import primerange

from ecdlp_barriers.fricke_orders import negative_sign_counts
from ecdlp_barriers.fricke_products import _dilate, _theta_basis
from ecdlp_barriers.fricke_rank import _dual, reduced_forms
from ecdlp_barriers.fricke_simultaneous import _hecke, _pivots
from ecdlp_barriers.prime_winding import presentation


PAPER = (Path(__file__).resolve().parents[2] / "preprints/explicit-class-field-theory"
         / "07-modular-curve-reciprocity-tower/modular_curve_reciprocity_tower.tex")


def _order(p, h):
    """First principal power of a prime over two via an odd norm solution."""
    for j in range(1, h+1):
        m = 4*2**j
        for v in range(1, isqrt(m//p)+1, 2):
            u = isqrt(m-p*v*v)
            if u % 2 and u*u+p*v*v == m:
                return j
    raise ArithmeticError("No principal power within the class number")


def _solve(rows, target):
    """Solve X rows = target on pivot columns, then check every coefficient."""
    idx = _pivots(rows.transpose().tolist())
    if len(idx) != rows.nrows():
        raise ArithmeticError("Noninvertible trace operator")

    def restrict(A):
        return fmpz_mat([[row[j] for j in idx] for row in A.tolist()]).transpose()

    X = restrict(rows).solve(restrict(target)).transpose()
    if X*rows != target:
        raise ArithmeticError("Trace equation failed at Sturm bound")
    return X


def _second_lift(rows):
    return fmpq_mat([[2*r[n//2-1] if n % 2 == 0 else 0
                      for n in range(1, len(r)+1)] for r in rows.tolist()])


def split_row(p):
    """Return d, d0, b+, b-, c_new, c in the notation of the manuscript."""
    small, bound = (p+1)//6, (p+1)//2
    length = 2*small*bound
    H, E = _theta_basis(p, length)
    d = len(H)
    if not d:
        return (0,)*6
    h = 2*d+1
    d0 = (h//_order(p, h)-1)//2
    E1 = _dilate(E, 1)
    E2 = _dilate(E[:bound+1], 2)
    A, T, F, J, translates = [], [], [], [], []
    for row in H:
        u = _dilate(row, 1)
        v = _dilate(row[:bound+1], 2)
        w = _dilate([row[2*n]+(row[n//2] if not n % 2 else 0)
                     for n in range(bound+1)], 1)
        # Truncate on extraction so these products work with python-flint 0.6.
        product = u*E1
        series = [int(product[i]) for i in range(length+1)]
        for n in range(1, small+1):
            translates.append(_hecke(series, n, 2*bound))
        A.append(series[1:bound+1])
        for rows, value in ((T, w*E1), (F, u*E2), (J, v*E1)):
            rows.append([int(value[i]) for i in range(1, bound+1)])
    A, T, F, J = map(fmpz_mat, (A, T, F, J))

    # Compute in the active level-p subspace containing the products h·2E.
    basis = [translates[i] for i in _pivots([r[:small] for r in translates])]
    U = fmpz_mat([r[:bound] for r in basis])
    TU = fmpz_mat([_hecke([0]+r, 2, bound) for r in basis])

    def project(sign):
        X = _solve(3*U-sign*TU, 2*A-sign*T)
        old = X*U
        new = fmpq_mat(F-sign*J)-(old-sign*_second_lift(old))
        return old, new

    u, plus = project(1)
    v, minus = project(-1)
    if (u.rank(), v.rank(), (v-u).rank()) != (d-d0, d, d):
        raise ArithmeticError("Incorrect old projection ranks")
    # Twice the new projection of F and twice its coefficient of the
    # second lift. The first lift disappears in the correction quotient.
    new, old = plus+minus, _second_lift(v-u)
    relations, vectors = presentation(p, True)
    wind = (fmpz_mat(vectors)*_dual(relations, len(vectors[0]))).transpose()
    base = wind.rank()

    def retained(rows):
        return fmpq_mat(wind.tolist()+rows.tolist()).rank()-base

    forced = negative_sign_counts(p, (p+1)//12, (p+1)//4-1)[1]
    if forced != 2*plus.rank() or retained(plus) != plus.rank() or retained(old):
        raise ArithmeticError("Unexpected split sign dimensions")
    return d, d0, plus.rank(), minus.rank(), retained(new), retained(new+old)


def main():
    for p, a in ((431, 9), (503, 3)):
        if a*a+p != 4*2**7 or len(list(reduced_forms(p))) != 21 or _order(p, 21) != 7:
            raise ArithmeticError("Nontrivial class quotient example failed")
    source = PAPER.read_text(encoding="utf-8")
    table = source.split("% BEGIN FRICKE RANKS")[1].split("% END FRICKE RANKS")[0]
    printed = {}
    for line in table.strip().splitlines():
        p, d, _, _, plus, minus, new, total, _, _ = map(int, line.strip().rstrip("\\").split("&"))
        if p % 8 == 7:
            printed[p] = d, plus, minus, new, total
    if list(printed) != [p for p in primerange(7, 264) if p % 8 == 7]:
        raise ArithmeticError("Incomplete prime list")
    for p, expected in printed.items():
        d, d0, plus, minus, new, total = split_row(p)
        if (d, plus, minus, new, total) != expected:
            raise ArithmeticError(f"Trace calculation disagrees with table at p={p}")
        print(p, d, d0, plus, minus, new, total, flush=True)
    print(f"Checked {len(printed)} split primes. The old projection contributes no central zeros.")


if __name__ == "__main__":
    main()
