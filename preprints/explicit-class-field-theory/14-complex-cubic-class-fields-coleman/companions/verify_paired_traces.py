"""Finite enclosures for the paired trace criterion in quartic_transfer.tex.

Run python3 -B verify_paired_traces.py in the Paper 14 companion directory.
This checks the numerical implications, not the trace field conditions.
"""

from math import prod
import json

from flint import acb, arb, ctx

from verify_quartic_transfer import (
    BEZOUT_A, BEZOUT_B, PAPER, cubic_roots_D31, decompress_T27_b27, eval_table, require,
)


def top_data():
    r, theta, radical = cubic_roots_D31(280)
    real_radical = acb(0, (2+r).sqrt())
    trace, coeff, _ = decompress_T27_b27()
    data = json.loads((PAPER / "results/bcg_R81_logs.json").read_text())
    require(data["parameters"] == [81, 180, 140, 78], "gamma parameters")
    cols = [[acb(arb(a), arb(b)) for a, b in data[key]]
            for key in ("logs13", "logs17")]
    require(all(len(c) == 27 for c in (*cols, BEZOUT_A, BEZOUT_B)), "length")

    values, real_lifts = [], []
    for j in range(27):
        w = 2*(2*arb.pi()*pow(2, j, 81)/81).cos()

        def squared_unit(t, d):
            return ((eval_table(trace, t, w) + eval_table(coeff, t, w)*d)/2)**2

        values.append(squared_unit(theta, radical))
        real_lifts.append(squared_unit(r, real_radical))
        log_z = sum(e*col[(j+8*k) % 27] for col, row in zip(cols, (BEZOUT_A, BEZOUT_B))
                    for k, e in enumerate(row))
        require(abs(log_z.exp()/values[j]-1)*10**150 < 1, f"initial ratio {j}")

    # The initial bound fixes the principal branches. Invert 13 + shift(8)
    # on the cyclic vector to avoid propagating both Bezout columns.
    errors = []
    for j, v in enumerate(values):
        q = (2*cols[0][j]).exp()*v**13*values[(j+8) % 27]
        require(abs(q-1)*10**153 < 1, f"smoothing branch {j}")
        errors.append(q.log())
    t = -arb(1)/13
    logs = [-sum(t**k*errors[(j+8*k) % 27] for k in range(27))/(13*(1-t**27))
            for j in range(27)]
    require(all(abs(e)*10**155 < 1 for e in logs), "log error")
    return values, real_lifts, logs


def triple_slope(values):
    """Derivative of half the cyclic squared-distance sum in the log radii."""
    a, b, d = sum(values), sum(1/w for w in values), prod(values)
    require(abs(b) < 100 and abs(d) < 4, "cubic coefficients")
    x = [abs(w).log() for w in values]
    tangent, unpaired = [], []
    for j, w in enumerate(values):
        require(1 < 100*abs(w) and abs(w) < 10**4 and abs(x[j]) < 10, "root size")
        require(100*abs(w-values[j-1]) > 9, "cubic separation")
        derivative = 3*w**2 - 2*a*w + d*b
        z = -d*(b*w-1)/(w*derivative)
        require(abs(z) < 1, "logarithmic derivative")
        tangent.append(-z.imag)
        unpaired.append((-d/derivative).real)

    def slope(y):
        return sum((x[j]-x[j-1])*(y[j]-y[j-1]) for j in range(3))

    first, second = slope(tangent), slope(unpaired)
    require(-430 < 1000*first < -429, "determinant derivative")
    require(-68 < 1000*second < -67, "unpaired derivative")
    print("Cubic slopes:", first.str(14), second.str(14))


def layer(s, data, bound):
    m = s//3
    units, real_lifts, logs = data
    values = [prod(units[j::s]) for j in range(s)]
    real_values = [prod(real_lifts[j::s]) for j in range(s)]
    errors = [sum(logs[j::s]) for j in range(s)]
    require(all(abs(e.expm1())*10**148 < 1 for e in errors), "projected error")
    if s == 3:
        triple_slope(values)

    product_bound, height_power = arb(1), arb(1)
    for t in range(m):
        projected = list(zip(values[t::m], errors[t::m]))
        real_trace = abs(sum(real_values[t::m]))
        product_bound *= 1 + real_trace
        height_power *= 1 + real_trace
        for sign in (1, -1):
            target = sum(v**sign for v, _ in projected)
            delta = sum(v**sign*(sign*e).expm1() for v, e in projected)
            modulus = abs(target + delta)
            lower = modulus.lower() if modulus > 1 else arb(1)
            product_bound *= abs(delta).upper()/lower
            height_power *= 1 + abs(target)
    # The full product at all archimedean places is the square of this product.
    require(product_bound < bound, f"s = {s}: height separation")
    require(height_power < 10**(14*s), f"s = {s}: algebraic trace height")
    print(f"s = {s}, separation product {product_bound.str(9)}, "
          f"admissible height {((1/bound)**(arb(1)/s)).str(9)}.")


def main():
    ctx.dps = 280
    data = top_data()
    for s, bound in ((3, "4.26e-309"), (9, "2.27e-929"), (27, "4.34e-2794")):
        layer(s, data, arb(bound))
    print("PASS. The trace conditions remain open.")


if __name__ == "__main__":
    main()
