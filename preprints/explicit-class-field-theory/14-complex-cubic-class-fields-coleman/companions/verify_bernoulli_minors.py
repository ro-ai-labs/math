"""Check missing-coordinate obstructions for the ordinary gamma moduli.

Run python3 -B verify_bernoulli_minors.py with python-flint 0.9.0.
Exact Bernoulli sums and the candidate log tables determine all entries.
The regulator identities, error box and logarithmic independence are inputs.
"""
from fractions import Fraction
from flint import acb, arb, arb_mat, ctx
from itertools import combinations
from verify_metric_log_rigidity import cubic_root, spectrum
from verify_unit_determinants import T3_D31, b3_D31, T9_D31, b9_D31, decompress_T27_b27
from verify_bernoulli_defect import bin_sums, sub, scale, add, require


def common_correction(d):
    """Solve the cyclic recurrence at p=13. Rational parts will drop out."""
    sums, labels = bin_sums(3*d)
    b = sums[13]
    p, shift = -13, labels[13 % (3*d)]
    require(shift % 3 != 0, "full period")
    c = [scale(Fraction(-2, p**d-1),
               add(*(scale(p**(d-1-i), b[(j+(i+1)*shift) % d])
                     for i in range(d)))) for j in range(d)]
    return [sub(x, scale(2, y)) for x, y in zip(c, b)]


def jacobian(d, logs):
    """Enclose all derivatives on a box around the candidate."""
    rows = [[arb(1)]*d]
    m = 3
    x = [v+arb(0, arb('2e-150')) for v in logs]
    while m <= d:
        w = [acb(0, 2*arb.pi()*i/m).exp() for i in range(m)]
        vals = {b: sum(w[b*j % m]*x[j] for j in range(d))
                for b in range(m) if b % 3}
        require(all(abs(y) > 0 for y in vals.values()), "denominator")
        rows.append([sum(w[b*i % m]/vals[b] for b in vals).real
                     for i in range(d)])
        m *= 3

    return rows

def compare(d, logs, corrections):
    matrix = jacobian(d, logs)
    n = len(matrix)-1
    masks = [J for J in combinations(range(d), n)
             if all(len({j % 3**i for j in J}) >= i for i in range(1,n+1))]
    a = cubic_root()
    def rational(q):
        return arb(q.numerator) / q.denominator
    w = [(a*rational(x[1])+a*a*rational(x[2])).imag for x in corrections]
    lo = arb(1)
    for shift in range(d):
        v = [sum(w[(j+shift) % d]*y for j,y in enumerate(row)) for row in matrix]
        for J in masks:
            M = arb_mat([[row[j] for j in J]+[x] for row,x in zip(matrix,v)])
            val = abs(M.det())
            require(val > arb("1e-10"), (shift, J, val))
            if val < lo: lo=val
    require(len(masks) == {3: 3, 9: 36, 27: 2916}[d], "number of subsets")
    print(f"d = {d}, {len(masks)*d} minors, minimum {lo.str(7)}")


def main():
    ctx.prec = 620
    for d, table in [(3, (T3_D31, b3_D31)), (9, (T9_D31, b9_D31)),
                     (27, decompress_T27_b27()[:2])]:
        compare(d, spectrum(d, *table)[0], common_correction(d))
    print("PASS. Interval minors only. No analytic algebraicity inferred.")


if __name__ == "__main__":
    main()
