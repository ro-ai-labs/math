"""Prove independence of explicit units at the first three positive layers.

Run from companions with python3 -B verify_unit_determinants.py.
Requires python-flint. No numerical analytic metrics are inputs.
"""

from pathlib import Path
import sys
from flint import acb, arb, arb_mat, ctx

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from verify_deg162_and_coleman41 import (
    T3_D31, b3_D31, T9_D31, b9_D31, decompress_T27_b27,
    vec_to_triples, e_mul, e_add, minpoly_w,
)


def require(condition, reason):
    if not condition:
        raise ArithmeticError(reason)


def cubic_root():
    d = 2**560
    lo, hi = 0, d
    while hi - lo > 1:
        mid = (lo + hi)//2
        if mid**3 + mid*d*d < d**3:
            lo = mid
        else:
            hi = mid
    r = arb(lo, 1)/d
    return acb(-r/2, (1+3*r*r/4).sqrt())


def eval_table(v, t, w):
    acc = acb(0)
    for i in range(len(v)-3, -1, -3):
        acc = acc*w + v[i] + t*(v[i+1]+t*v[i+2])
    return acc


def check(m, T, b):
    g = minpoly_w(m)
    P, Q = vec_to_triples(T, m), vec_to_triples(b, m)
    # The norm-one identity is checked before invoking logarithms.
    from flint import fmpz_poly
    theta_plus_two = [fmpz_poly([k]) for k in (2, 1, 0)]
    pell = e_add(e_mul(P, P, g), e_mul(theta_plus_two, e_mul(Q, Q, g), g))
    require(pell == [4, 0, 0], "Pell identity")
    t = cubic_root()
    d = (-2-t).sqrt()
    logs = []
    for j in range(m):
        w = 2*(2*arb.pi()*pow(2, j, 3*m)/(3*m)).cos()
        v = (eval_table(T, t, w)+eval_table(b, t, w)*d)/2
        logs.append(2*abs(v).log())
    matrix = arb_mat([[logs[(i+j) % m] for i in range(m)] for j in range(m)])
    det = abs(matrix.det())
    require(det > 0 and det.rel_accuracy_bits() > 200, "rank not certified")
    lo, hi, scale = {3: (13836, 13837, -2), 9: (12556, 12557, 9),
                     27: (73319, 73321, 54)}[m]
    value = det * 10**max(-scale, 0)
    unit = 10**max(scale, 0)
    require(lo*unit < value < hi*unit, "printed determinant bounds")
    print("m =", m, "absolute determinant", det.str(15))


if __name__ == "__main__":
    ctx.prec = 576
    check(3, T3_D31, b3_D31)
    check(9, T9_D31, b9_D31)
    T27, b27, _ = decompress_T27_b27()
    check(27, T27, b27)
    print("PASS. Ranks 3, 9 and 27 for both the units and their squares.")
