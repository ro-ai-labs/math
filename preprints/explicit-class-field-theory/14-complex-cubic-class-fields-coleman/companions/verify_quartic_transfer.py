"""Finite checks for the quartic transfer and conductor-81 determinant.

Run python3 -B verify_quartic_transfer.py with python-flint 0.9.0.
For fresh logarithm enclosures use the parent paper's gamma verifier.
"""

from itertools import permutations, product
import json
from math import factorial, prod
from pathlib import Path
import sys

from flint import acb, arb, arb_mat, ctx, fmpz_mpoly_ctx, fmpz_poly, nmod_poly

PAPER = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(PAPER / "companions"), str(PAPER / "src")]
from verify_unit_determinants import eval_table, require
from verify_deg162_and_coleman41 import decompress_T27_b27
from verify_bcg_elliptic_gamma import BEZOUT_A, BEZOUT_B, cubic_roots_D31


def signed_actions():
    x = fmpz_poly([0, 1])
    # The elementary symmetric functions of -2-theta_i are -6,13,-11.
    require(-((-2-x)**3+(-2-x)-1) == x**3+6*x**2+13*x+11, "radicands")
    s1, s2, s3 = -6, 13, -11
    z = 2*x+1
    f = x**4+2*x**3-5*x**2+5*x-2
    require(z**4-2*s2*z**2-8*s3*z+s2**2-4*s1*s3 == 16*f, "resolvent")
    require(f.resultant(f.derivative()) == -31*11**2, "discriminant")
    require((x*x+x-3)**2+11*(x-1) == f, "local equation")
    require(all(pow(d, 5, 11) == 10 for d in (13, -1)), "inertia at 11")
    signs = list(product((1, -1), repeat=3))
    even = [s for s in signs if prod(s) == 1]
    require(even[1] == (1, -1, -1), "pair convention")
    images, close = set(), 0
    for p, s in product(permutations(range(3)), signs):
        # Pull back the signs of the three pair products.
        action = [even.index(tuple(prod(s)*s[i]*t[p[i]] for i in range(3)))
                  for t in even]
        images.add(tuple(action))
        require(sum(k == j for j, k in enumerate(action)) ==
                1+prod(s)*sum(s[i] for i in range(3) if p[i] == i),
                "twisted character identity")
        if p[0] == 0 and s[0] == 1:
            pair = {0, 1} if prod(s) == 1 else {2, 3}
            require(set(action[:2]) == pair, "pair descent")
        if p == (1, 0, 2) and s == (1, 1, -1):
            require(action == [3, 1, 2, 0], "complex conjugation")
        close += int(p[2] == 2 and s[0] == s[1])
    require(len(images) == 24 and close == 8, "S4 and gap count")
    e = (arb(1)/40).exp()
    require((e-1)*(e+1)**5 < 1, "log gap")
    print("All 48 signed permutations, the quartic and the local identity pass.")


def signed_base():
    """Clear denominators in the full unit identity, then check its sign at 11."""
    ring = fmpz_mpoly_ctx.get(("a", "b", "c", "s", "t"), ordering="lex")
    a, b, c, s, t = ring.gens()
    radicals = (a, b, c)
    theta = (t, s, -s-t)
    z = a*b+a*c+b*c-1  # 2 beta
    lhs = 22*prod(2+r+r*r+d for r, d in zip(theta, radicals))
    rhs = 11*(-8+12*z-6*z*z-z**3) + a*b*c*(z**3+6*z*z-4*z+40)
    delta = lhs-rhs
    for d, r in zip(radicals, theta):
        delta %= d*d+2+r
    delta %= s*s+t*s+t*t+1
    delta %= t**3+t-1
    require(not delta, "quartic base unit expansion")
    x = fmpz_poly([0, 1])
    require((x**3+x-1).resultant(x**2+x+2) == 1, "unit normalization")
    beta = nmod_poly([0, 1], 11)
    g = beta**2+beta-3
    trace = (-1+3*beta-3*beta**2-beta**3) % g
    require(trace == 2*beta+4, "residue trace")
    prev, now = 2, trace
    for _ in range(2, 62):
        prev, now = now, (trace*now-prev) % g
    require(now == nmod_poly([2], 11), "residue sign")
    print("Signed base unit, its norm and the square condition at 11 pass.")


def operator(m, expected):
    def eta(x):
        return {0: 0, 1: 1, 10: -1}[pow(x, 5, 11)]

    R = 3*m
    coeffs = []
    for j in range(m):
        a = pow(2, j, R)
        b, remainder = divmod(-sum(t*eta(a+t*R) for t in range(11)), 11)
        require(not remainder and abs(b) <= 5, "integral coefficient")
        coeffs.append(b)
    require([sum(coeffs[i::3]) for i in range(3)] == [-1, 0, 1], "projection")
    if m == 27:
        require(sum(map(abs, coeffs)) == 20, "operator bound")
    value = abs(fmpz_poly([1]*m).resultant(fmpz_poly(coeffs)))
    require(value == expected and value//m % 3 != 0, "relative order")
    print(f"m = {m}, relative class number of J/F = {value}")


def determinant(logs):
    m = len(logs)
    return abs(arb_mat([[logs[(i+j) % m] for j in range(m)]
                        for i in range(m)]).det())


def estimates():
    data = json.loads((PAPER / "results/bcg_R81_logs.json").read_text())
    require(data["parameters"] == [81, 180, 140, 78], "gamma parameters")
    _, theta, d = cubic_roots_D31(260)
    T, b, _ = decompress_T27_b27()
    columns = [[acb(arb(a), arb(c)) for a, c in data[key]]
               for key in ("logs13", "logs17")]
    require(all(len(col) == 27 for col in (*columns, BEZOUT_A, BEZOUT_B)),
            "wrong length")
    analytic, algebraic, roots = [], [], []
    for j in range(27):
        w = 2*(2*arb.pi()*pow(2, j, 81)/81).cos()
        v = (eval_table(T, theta, w)+eval_table(b, theta, w)*d)/2
        total = sum(e * col[(j+8*k) % 27] for col, row in
                    zip(columns, (BEZOUT_A, BEZOUT_B)) for k, e in enumerate(row))
        require(abs(total.exp()/v**2 - 1)*10**150 < 1, f"ratio {j}")
        analytic.append(total.real)  # log |A| = r/2
        algebraic.append(2*abs(v).log())
        roots.extend((v**2, 1/v**2))
    require(prod(1+abs(z)+abs(1/z) for z in roots[::2]) < 10**391, "height")
    for j, z in enumerate(roots):
        require(all(abs(y/z-1)*1000 > 1 for k, y in enumerate(roots) if k != j), f"root separation {j}")
    print("The 54 reciprocal roots are separated. Product of height factors < 10^391.")
    for j in range(27):
        error = columns[0][j].real + (13*algebraic[j]+algebraic[(j+8) % 27])/2
        require(2*abs(error)*10**155 < 3, f"single-prime error {j}")
    for m in (3, 9, 27):
        # Sum over the fibres of the conductor-81 norm map.
        def project(vec):
            return [sum(vec[j::m]) for j in range(m)]

        ratio = determinant(project(analytic))/determinant(project(algebraic))
        require(abs(ratio-1)*10**120 < 1, f"determinant comparison {m}")
    require(3**78*11**27 > 2**162*(arb(300)/8).exp(), "short unit bound")
    require(arb(3).sqrt()**9 * 73321 * 10**54 < 82*10**46 * 12556*10**9,
            "kernel covolume")
    bound = 82*10**46 * 2**18 * factorial(9)/(arb.pi()**9*300**9)
    require(bound < 134*10**30, "packing bound")
    print("27 ratios within 10^-150, all three determinant ratios within 10^-120 of one.")


if __name__ == "__main__":
    ctx.prec = 256
    signed_actions()
    signed_base()
    for m, order in [(3, 3), (9, 9*199), (27, 27*199*582229800307)]:
        operator(m, order)
    estimates()
    print("PASS. No exact equality of phases or metrics is assumed.")
