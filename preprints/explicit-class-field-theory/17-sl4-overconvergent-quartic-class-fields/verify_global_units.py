#!/usr/bin/env python3
"""Enumerate the quartics in global_units.tex using integer and rational arithmetic.

Run python3 -B verify_global_units.py. The optional --write regenerates
results/global_units.json without a bound on the field discriminant.
"""

import argparse
import json
from collections import Counter
from itertools import product
from math import isqrt
from pathlib import Path
from runpy import run_path

import flint
from flint import fmpz_mat, fmpz_poly


ROOT = Path(__file__).resolve().parent
UNITS = run_path(str(ROOT / "verify_stickelberger.py"))
BASE = UNITS["BASE"]
RESULT = ROOT / "results" / "global_units.json"
MU4 = ((1, 0), (0, 1), (-1, 0), (0, -1))
BITS = tuple(product(range(2), repeat=4))


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def mul(a, b):
    x, y = a
    u, v = b
    return (x*u - y*v, x*v + y*u)


def bar(a):
    return (a[0], -a[1])


def norm(a):
    return a[0]**2 + a[1]**2


def orbit(z, a, b):
    for w, x, y in ((z, a, b), (bar(z), bar(a), bar(b))):
        for u in MU4:
            yield w, mul(u, x), mul(mul(u, u), y)


def triples():
    aa = [a for a in product(range(-12, 13), repeat=2) if norm(a) <= 144]
    for z in MU4:
        bb = [b for b in product(range(-54, 55), repeat=2)
              if norm(b) <= 54**2 and norm(b) % 3 and b == mul(z, bar(b))]
        for a, b in product(aa, bb):
            if (z, a, b) == min(orbit(z, a, b)):
                yield z, a, b


def trace_polynomial(z, a, b):
    """Descend the Gaussian quartic and verify the full polynomial identity."""
    A = 2*a[0]
    B = 2*b[0] + norm(a) - 36
    C = 18*mul(z, bar(a))[0] + 2*mul(a, bar(b))[0] - 27*A
    D = 162*z[0] + 18*mul(bar(z), mul(a, a))[0] + norm(b) - 486 - 18*B
    coeff = [D, C, B, A, 1]
    descending = [(1, 0), a, b, mul((9, 0), mul(z, bar(a))), mul((81, 0), z)]
    re, im = (fmpz_poly([pair[i] for pair in reversed(descending)]) for i in range(2))
    t = fmpz_poly([0, 1])
    require(re**2 + im**2 == sum(c*t**(4-j)*(t*t+9)**j for j, c in enumerate(coeff)),
            "trace polynomial mismatch")
    return coeff


def admissible(coeff):
    D, C, B, A, _ = coeff
    f = fmpz_poly(coeff)
    disc = int(f.resultant(f.derivative()))
    if disc <= 0 or isqrt(disc)**2 == disc:
        return False
    if f(-6) <= 0 or f(6) <= 0 or BASE["sturm_real_roots_in_open"](flint, coeff, -6, 6) != 4:
        return False
    g = fmpz_poly([4*B*D - A*A*D - C*C, A*C - 4*D, -B, 1])
    return f.factor()[1][0][0].degree() == 4 and g.factor()[1][0][0].degree() == 3


def local_type(a, b):
    x, y = mul(a, a)
    d = (x - 4*b[0], y - 4*b[1])
    if norm(d) % 3 == 2:
        return "irreducible"
    if norm(d) % 3 == 1:
        return "split"
    require(any(k % 9 for k in d), "repeated root needs further lifting")
    return "ramified"


def mult(matrices, row):
    return BASE["mul_mat_of_vec"](flint, matrices, row)


def saturated_basis(coeff):
    """Saturate the power basis at two by testing characteristic polynomials."""
    powers = BASE["comp_powers"](flint, coeff[::-1])
    B, d = powers[0], 1
    while True:
        rows = B.tolist()
        for bits in BITS[1:]:
            w = [sum(x*y for x, y in zip(bits, col)) for col in zip(*rows)]
            cp = mult(powers, w).charpoly()
            if all(int(cp[k]) % (2*d)**(4-k) == 0 for k in range(4)):
                old = int(B.det())
                B = fmpz_mat(fmpz_mat((2*B).tolist() + [w]).hnf().tolist()[:4])
                require(int(B.det()) == 8*old, "incorrect saturation step")
                d *= 2
                break
        else:
            break

    C = B.transpose()
    matrices = []
    for row in B.tolist():
        t = C.solve(mult(powers, row)*C)/d
        require(all(k.denominator == 1 for k in t.entries()), "nonintegral product")
        matrices.append(fmpz_mat([[k.numerator for k in r] for r in t.tolist()]))
    index, rem = divmod(d**4, int(B.det()))
    require(rem == 0, "saturated index")
    return matrices, index


def conductor_norm(matrices):
    # Each coset of the integral closure modulo O_K[i] has a unique
    # representation (x+iy)/2 for residues x,y modulo 2.
    squares = Counter()
    for x in BITS:
        square = mult(matrices, x)*fmpz_mat([[t] for t in x])
        squares[tuple(int(t) % 4 for t in square.entries())] += 1
    index = sum(n*squares[tuple(-t % 4 for t in key)] for key, n in squares.items())
    norm_f, rem = divmod(256, index**2)
    require(rem == 0, "conductor norm")
    return norm_f


def check_examples():
    """Identify each field by the full minimal polynomial of t=3(u+1/u)."""
    entries = [(c["tag"], c["poly"], c["r2"], c["A_u"], c["B_u"])
               for c in BASE["BENCHMARK_FIELDS"]]
    entries += [(tag, f, 0, a, b) for tag, f, a, b in UNITS["EXTRA"]]
    examples = {}
    for tag, f, r, a, b in entries:
        trace = UNITS["EXPECTED"][tag][3]
        UNITS["verify_unit"](f, a, b, trace)
        powers = BASE["comp_powers"](flint, f)
        cp = mult(powers, trace).charpoly()
        require(cp.factor()[1][0][0].degree() == 4, "trace degree")
        label = tuple(map(int, cp.coeffs()))
        require(label not in examples, "repeated trace polynomial")
        examples[label] = tag

        # Test the original monogenic order, which has index four for D99584.
        F = fmpz_poly(f[::-1])
        require(F(r) % 2 == 0 and F.derivative()(r) % 2 == 0, "Taylor quotient")
        for x in product(range(4), repeat=4):
            q = int(mult(powers, x).det()) % 4
            if q % 2:
                require(q == (1 + 2*fmpz_poly(list(x)).derivative()(r)) % 4,
                        f"dyadic character mismatch in {tag}")
    return examples


def enumerate_fields():
    examples = check_examples()
    output = []
    counts = Counter()
    seen = set()
    for z, a, b in triples():
        counts["tried"] += 1
        coeff = trace_polynomial(z, a, b)
        if not admissible(coeff):
            continue
        kind = local_type(a, b)
        counts[kind] += 1
        if kind != "irreducible":
            continue
        # The trace itself gives a residue-field generator.
        require(flint.nmod_poly(coeff, 3).factor()[1][0][0].degree() == 4,
                "unexpected reduction at 3")
        mats, index = saturated_basis(coeff)
        norm_f = conductor_norm(mats)
        aliases = {tuple(trace_polynomial(*t)) for t in orbit(z, a, b)}
        require(not seen.intersection(aliases), "duplicate trace polynomial")
        seen.update(aliases)
        record = {"zeta": z, "a": a, "b": b, "trace_polynomial_ascending": coeff,
                  "trace_index_2_part": index, "conductor_norm": norm_f}
        for alias in aliases:
            if alias in examples:
                tag = examples.pop(alias)
                require("example" not in record, "isomorphic example fields")
                require(norm_f == UNITS["EXPECTED"][tag][1], "conductor mismatch")
                record["example"] = tag
        output.append(record)
    require(not examples, f"examples missing from enumeration {examples}")
    require(counts == {"tried": 14458, "split": 70, "ramified": 18, "irreducible": 168},
            f"unexpected counts {counts}")
    hist = Counter(row["conductor_norm"] for row in output)
    require(hist == {1: 52, 4: 50, 16: 51, 64: 14, 256: 1}, f"conductor histogram {hist}")
    return sorted(output, key=lambda row: (row["zeta"], row["a"], row["b"]))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="regenerate results/global_units.json")
    args = parser.parse_args()
    fields = enumerate_fields()
    content = "[\n" + ",\n".join("  " + json.dumps(row) for row in fields) + "\n]\n"
    if args.write:
        RESULT.write_text(content)
    require(RESULT.read_text() == content, "global_units.json differs from enumeration")
    print(f"{len(fields)} fields. Rows of the six examples, starting at one:")
    for j, field in enumerate(fields, 1):
        if "example" in field:
            print(j, field["example"], field["conductor_norm"])


if __name__ == "__main__":
    main()
