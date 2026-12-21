#!/usr/bin/env python3
"""Certify the two prospective fields and their signed predictions in Paper 17.

Run with python3 -B prospective_fields.py. The inputs are the pinned JSON file
and the arithmetic routines of the two Paper 17 verifiers. No torus, lift or
period data enter the calculation. The analytic tail and class-number rounding
arguments for the arithmetic exponent are in stickelberger.tex.
"""

from hashlib import sha256
from itertools import product
import json
from pathlib import Path

import verify_paper17 as v

v._maybe_add_repo_pylibs(False)
import flint
import verify_stickelberger as stick


PREDICTIONS = Path(__file__).resolve().parent / "results/prospective_predictions.json"
DIGEST = "cff41890947d07ba938489423bb4b540da93639ed76c5312cc1e92c67328f251"


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def verify_field(row, powers):
    """Certify each quartic and the character on its dyadic units."""
    poly, disc = row["poly"], row["disc"]
    # Eisenstein at two gives uniformizer alpha and Taylor basis at zero.
    require(poly[-1] % 4 == 2 and all(x % 2 == 0 for x in poly[1:]), "Eisenstein at 2")
    f, conductor, dyadic = stick.verify_field(poly, disc)
    require(conductor == 4 and not dyadic, "dyadic conductor")
    count = stick.verify_class_one(f, disc)
    require(count == {123968: 7, 640256: 22}[disc], "Minkowski prime count")

    # The norm mod 4 of a unit depends only on its class mod 2. Indeed
    # N(1+2x) = 1+2 Tr(x) mod 4, and all integral traces are even here.
    require(all(sum(m[i, i] for i in range(4)) % 2 == 0 for m in powers),
            "odd trace in the power basis")
    for a, b, c in product(range(2), repeat=3):
        m = v.mul_mat_of_vec(flint, powers, [1, a, b, c])
        require(int(m.det()) % 4 == (-1)**a % 4, "norm and Taylor character disagree")

    # Compare 2 L(0,chi) with the recorded exponent, using outward rounding.
    with flint.ctx.workprec(120):
        value = stick.special(stick.coefficients(f, dyadic), disc * conductor)
        exponent = row["arithmetic_exponent"]
        require(exponent % 4 == 0 and
                abs(value - exponent//2) + stick.error_budget() < flint.arb(1)/1000,
                "arithmetic exponent")


def positive_generators(row, powers):
    """Build the prescribed positive basis in the original power coordinates."""
    units = [v.mul_mat_of_vec(flint, powers, u) for u in row["eta"]]
    require(all(abs(m.det()) == 1 for m in units), "nonunit among eta")
    inverses = []
    for m in units:
        inverse = flint.fmpq_mat(m).inv()
        require(all(x.q == 1 for x in inverse.entries()), "nonintegral inverse")
        inverses.append(flint.fmpz_mat([[int(x.p) for x in r] for r in inverse.tolist()]))

    matrices = []
    for exponents in row["exponents"]:
        g = powers[0]
        for j, e in enumerate(exponents):
            g = g * (units[j] if e >= 0 else inverses[j])**abs(e)
        if sum(g[j, j] for j in range(4)) < 0:
            g = -g
        require(g.det() == 1 and g * powers[1] == powers[1] * g, "unit action")
        require(v.sturm_positive_real_roots(flint, list(map(int, g.charpoly().coeffs()))) == 4,
                "generator is not totally positive")
        raw = tuple(tuple(map(int, r)) for r in g.tolist())
        require(v.coset_112_2(raw) == (((1, 0, 0, 0), (0, 1, 0, 0)), 1),
                "generator outside kernel of the Taylor character")
        matrices.append(raw)

    sign, _ = v.certify_oriented_regulator_sign(flint, row["poly"], powers[0].tolist(), matrices)
    require(sign == row["regulator_sign"], "regulator orientation")
    vectors = [[r[0] for r in m] for m in matrices]
    proof = v.certify_fundamental_and_positive_units_zero_float(
        flint, row["poly"], row["eta"], vectors, row["exponents"], expected_det=4)
    require(proof["unit_sign_F2_rank_with_minus1"] == 3 and
            proof["subgroup_index_in_O_plus_units"] == 1, "unit signature or index")
    return matrices


def projected_log(row, precision):
    """Orient i by v_3(A+iB)=1 and evaluate (1-sigma) log_3(u)."""
    poly, c, d = row["poly"], row["C"], row["D"]
    a = [6 + c[0], *c[1:]]
    # C²+D²=36 gives (A+iB)/(A-iB)=(C+iD)/6 with A=6+C, B=D.
    f = flint.fmpz_poly(poly[::-1])
    require(not (flint.fmpz_poly(c)**2 + flint.fmpz_poly(d)**2 - 36) % f,
            "norm identity for 6u")
    for mult_i, trace in [(False, c), (True, [-x for x in d])]:
        proof = v.exact_minpoly_of_unit(flint, poly, a, d, mult_i)
        require(proof["t3_Zalpha"] == trace, "trace of 3u or 3iu")

    # Lift two extra digits to allow division by 18 in the direct formula.
    high = v.ExactQ81(poly, precision + 2)
    one = (1, 0, 0, 0)
    i = next(x for x in product(range(3), repeat=4)
             if tuple(t % 3 for t in high.mul(x, x)) == (2, 0, 0, 0))
    for _ in range((high.K - 1).bit_length()):
        error = high.add(high.mul(i, i), one)
        i = high.sub(i, high.mul(error, high.inv(high.scale(2, i))))
    if high.v3_elem(high.add(a, high.mul(i, d))) == 0:
        i = high.scale(-1, i)
    require(high.mul(i, i) == high.scale(-1, one) and high.frob(i) == high.scale(-1, i),
            "oriented square root of -1")
    bi = high.mul(i, d)
    num, den = high.add(a, bi), high.sub(a, bi)
    require(high.v3_elem(num) == 1 and high.v3_elem(den) == 0, "oriented 3-adic valuation")
    direct = high.add(c, bi)
    require(high.v3_elem(direct) == 2, "valuation of 6u")
    field = v.ExactQ81(poly, precision)
    unit = field.mul(tuple(x//3 for x in num), field.inv(den))
    require(unit == field.scale(pow(2, -1, field.MOD), tuple(x//9 for x in direct)),
            "two formulas for u/3 disagree")
    logarithm = field.log3(unit)
    require(field.exp3(field.scale(80, logarithm)) == field.pow_elem(unit, 80),
            "logarithm check")
    result = field.sub(logarithm, field.frob(logarithm))
    require(field.trace(result) == 0 and field.v3_elem(result) == 1,
            "trace-free logarithm")
    return field, result


def certify():
    """Verify the pinned predictions and return the ordered generators by discriminant."""
    data = PREDICTIONS.read_bytes()
    require(sha256(data).hexdigest() == DIGEST, "prospective prediction digest")
    payload = json.loads(data)
    precision = payload["precision"]
    require(precision == 11 and [r["disc"] for r in payload["fields"]] == [123968, 640256],
            "precision or list of fields")
    result = {}
    for row in payload["fields"]:
        powers = v.comp_powers(flint, row["poly"])
        verify_field(row, powers)
        result[row["disc"]] = positive_generators(row, powers)
        field, value = projected_log(row, precision)
        _, higher = projected_log(row, precision + 6)
        require(value == tuple(x % field.MOD for x in higher), "inconsistent precision")
        for key, exponent in [("constant", 8), ("arithmetic", row["arithmetic_exponent"])]:
            prediction = field.scale(-row["regulator_sign"] * exponent, value)
            require(list(prediction) == row[key] and field.trace(prediction) == 0,
                    f"D{row['disc']} {key} prediction")
        difference = field.sub(row["constant"], row["arithmetic"])
        require(field.v3_elem(difference) == 1, "predictions should differ modulo 9")
    return result


if __name__ == "__main__":
    for discriminant, generators in certify().items():
        print(f"D{discriminant} certified {len(generators)} positive generators "
              "and both signed predictions modulo 3^11")
