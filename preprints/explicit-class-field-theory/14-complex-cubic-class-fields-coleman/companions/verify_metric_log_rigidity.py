"""Finite checks for the conditional metric-rigidity criterion.

Place in Paper 14 companions and run python3 -B verify_metric_log_rigidity.py.
Needs python-flint 0.9.0. Only the exact algebraic unit coefficient tables,
their evaluation routine and the printed bounds enter. This file does not
verify the transcendence hypothesis, regulator indices or analytic error.
"""

from math import gcd

from flint import acb, arb, ctx, fmpz_mat
from verify_unit_determinants import (
    T3_D31, b3_D31, T9_D31, b9_D31, decompress_T27_b27, eval_table,
)


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


def cubic_root():
    scale = 2**1300
    lo, hi = 0, scale
    while hi - lo > 1:
        m = (lo + hi) // 2
        if m**3 + m * scale**2 < scale**3:
            lo = m
        else:
            hi = m
    r = arb(lo, 1) / scale
    return acb(-r / 2, (1 + 3*r*r/4).sqrt())


def spectrum(d, trace, coeff):
    t = cubic_root()
    a = (-2-t).sqrt()
    if abs(t + t*t + a) < 2:
        a = -a
    require(abs(t + t*t + a) > 2, "orientation")
    logs = []
    for i in range(d):
        w = 2*(2*arb.pi()*pow(2, i, 3*d)/(3*d)).cos()
        v = (eval_table(trace, t, w) + a*eval_table(coeff, t, w))/2
        logs.append(4*abs(v).log())
    xi = [acb(0, 2*arb.pi()*i/d).exp() for i in range(d)]
    values = {b: sum(xi[b*j % d]*x for j, x in enumerate(logs))
              for b in range(d) if b % 3}
    require(all(abs(x) > {3: 22, 9: 120, 27: 500}[d]
                for x in values.values()), "primitive coefficient bound")
    return logs, xi, values


def first_layer():
    logs, _, values = spectrum(3, T3_D31, b3_D31)
    p = 578816867132356665220184691076938199835915439414992380869452332981384097081031
    q = 93041263004611421324977477406648426280034482196517967405937347602416189621016
    x = logs[0] - logs[2]
    alpha = (logs[1] - logs[0])/x
    require(x > 3 and abs(values[1]) < 23, "first coefficient")
    require(gcd(p, q) == 1 and 9*10**76 < q < 10**77 and
            q*abs(q*alpha - p) < 1, "rational approximation")
    bound = 16*10**150
    require(3*bound < (7*10**75)**2 and 4*bound <= (8*10**75)**2,
            "Eisenstein norm and numerator")
    require(4*7*23*10**75*10**79 < 9*10**156,
            "linear form")
    require(8*10**75*10**79 + 2*q*q < q*10**79, "determinant test")
    print("d = 3,  Q |Q alpha - P| =", (q*abs(q*alpha-p)).str(10))


def trace_lattices(d, trace, coeff):
    """Integer lattice certificate. LLL merely suggests a new basis."""
    _, xi, values = spectrum(d, trace, coeff)
    scale = 10**155
    lower = {9: 5*10**131, 27: 3*10**145}[d]
    bound = {9: 16*10**130, 27: 8*176*10**25*10**117}[d]
    f = len(values)
    require(f*8 < {9: 120, 27: 500}[d] and 2*bound < lower,
            "trace and degree margins")
    count = 0
    for u in values:
        if u == 1:
            continue
        row = []
        for k in range(f):
            v = sum(xi[b*k % d]*x/values[b*u % d] for b, x in values.items())
            require(v.imag.contains(0), "real trace")
            x = scale*v.real
            n = int(x.mid().floor().unique_fmpz())
            require(abs(x - n) < 1, "rounding certificate")
            row.append(n)
        mat = fmpz_mat([[1] + row] +
                       [[0] + [scale*int(i == j) for j in range(f)]
                        for i in range(f)])
        basis, change = mat.lll(transform=True)
        require(basis == change*mat and abs(change.det()) == 1,
                "same lattice")
        inv = basis.inv()
        require(basis*inv == fmpz_mat([[int(i == j) for i in range(f+1)]
                                       for j in range(f+1)]), "inverse")
        for j in range(f+1):
            require(lower*sum(abs(inv[i, j]) for i in range(f+1)) < 1,
                    f"inverse column sum for d={d}, u={u}, j={j}")
        count += 1
    require(count == f-1, "permutation coverage")
    print(f"d = {d},  {count} nonidentity multipliers, min sup norm > {lower:.0e}")


def main():
    ctx.prec = 1344
    require(27*15**2 < 80**2, "Fourier error")
    for d in (3, 9, 27):
        for p in (2, 5):
            require(len({pow(p, k, d) for k in range(d)}) == 2*d//3,
                    "inertness")
    first_layer()
    trace_lattices(9, T9_D31, b9_D31)
    trace, coeff, _ = decompress_T27_b27()
    trace_lattices(27, trace, coeff)


if __name__ == "__main__":
    main()
