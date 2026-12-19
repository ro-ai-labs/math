"""Finite separation estimates for the quadratic phase obstruction.

Run python3 -B verify_phase_obstruction.py in the companion directory.
Requires python-flint and Paper 14's saved conductor-81 log enclosures.
The metric condition and the field exclusion are separate arithmetic claims.
"""

from itertools import permutations
import json
from math import prod

from flint import acb, arb, ctx

from verify_base_phase import main as verify_base_product
from verify_quartic_transfer import (
    BEZOUT_A, BEZOUT_B, PAPER, cubic_roots_D31, decompress_T27_b27, eval_table, require,
)


def top_units():
    data = json.loads((PAPER / "results/bcg_R81_logs.json").read_text())
    require(data["parameters"] == [81, 180, 140, 78], "gamma parameters")
    cols = [[acb(arb(a), arb(b)) for a, b in data[key]]
            for key in ("logs13", "logs17")]
    require(all(len(c) == 27 for c in (*cols, BEZOUT_A, BEZOUT_B)), "length")
    _, theta, radical = cubic_roots_D31(260)
    u = (theta + theta**2 + radical)/2
    require(abs(u) > 1, "embedding")
    trace, coeff, _ = decompress_T27_b27()
    values = []
    for j in range(27):
        w = 2*(2*arb.pi()*pow(2, j, 81)/81).cos()
        v = (eval_table(trace, theta, w) + eval_table(coeff, theta, w)*radical)/2
        total = sum(e*col[(j + 8*k) % 27]
                    for col, row in zip(cols, (BEZOUT_A, BEZOUT_B))
                    for k, e in enumerate(row))
        require(abs(total.exp()/v**2 - 1)*10**150 < 1, f"top ratio {j}")
        values.append(v**2)
    require((10**150 + 1)**9 - 10**1350 < 10**1202, "lower-layer error")
    return -u, values


def separation(R, values):
    """Check all ordered pairs, including each unit against its inverse."""
    points = [w for v in values for w in (v, 1/v)]
    phases = [w/w.conjugate() for w in points]
    count = 0
    for j, k in permutations(range(len(points)), 2):
        dr = abs(abs(points[j]/points[k])-1)
        dp = abs(phases[j]/phases[k]-1)
        if R == 1:
            require(5*dr > 2 and dp > 1, "base separation")
        else:
            require(50*dr > 1 and 1000*dp > 1, f"R={R}, pair {j}, {k}")
        count += 1
    print(f"R = {R}, {count} ordered pairs pass both separation tests.")


def main():
    verify_base_product()
    ctx.dps = 260
    base, top = top_units()
    separation(1, [base])
    # Norms on squared units and on analytic values hold between positive layers.
    for m in (3, 9, 27):
        separation(3*m, [prod(top[j::m]) for j in range(m)])
    print("PASS. No exact equality or exclusion of a field is inferred.")


if __name__ == "__main__":
    main()
