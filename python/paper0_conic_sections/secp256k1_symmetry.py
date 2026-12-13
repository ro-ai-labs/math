"""Conics with rotationally symmetric abscissae, including the SEC 2 example.

Run with Python 3 to print the exact counts, a signed six-point witness, and
the range of the independent small-field enumeration.
"""

import json
from math import isqrt

from secp256k1_support_counts import BASE_ORDER, FIELD_PRIME, conic_sign_count
from signed_fiber_experiment import Field, certificate, check_norm, ordinate, point_sum


def character(value, p):
    residue = pow(value % p, (p - 1) // 2, p)
    return -1 if residue == p - 1 else residue


def curve_trace(p, b):
    """Direct point count, used only over small prime fields."""
    return -sum(character(x**3 + b, p) for x in range(p))


def coset_count(p, b, trace_square, trace_negative_fourth):
    """Unordered a*mu_6 with both square classes and no branch root."""
    branch_roots = 6 if pow(b, (p - 1) // 3, p) == 1 else 0
    numerator = p + character(-1, p) + trace_square + trace_negative_fourth - branch_roots
    count, remainder = divmod(numerator, 12)
    assert remainder == 0
    return count


def small_field_check():
    """Compare the character-sum formula to an explicit partition into cosets."""
    curves = fields = 0
    for p in range(7, 212, 6):
        if any(p % d == 0 for d in range(2, isqrt(p) + 1)):
            continue
        fields += 1
        supports = {}
        for x in range(1, p):
            supports.setdefault(pow(x, 6, p), []).append(x)
        assert all(len(support) == 6 for support in supports.values())
        traces = {b: curve_trace(p, b) for b in range(1, p)}
        for b in range(1, p):
            mixed = sum({character(x**3 + b, p) for x in xs} == {-1, 1}
                        for xs in supports.values())
            assert mixed == coset_count(p, b, traces[b*b % p], traces[-b**4 % p])
            # This congruence pins down the second elliptic trace at the large prime.
            assert (traces[b*b % p] - traces[b] * pow(b, (p-1)//6, p)) % p == 0
            curves += 1
    return {"prime_bound": 211, "primes_1_mod_6": fields, "nonzero_coefficients_checked": curves}



def relative_scale_check():
    """For b=7, test the genus-two formula against whole pairs of cube-root orbits."""
    cases = 0
    for p in range(13, 212, 6):
        if any(p % d == 0 for d in range(2, isqrt(p) + 1)) or pow(7, (p-1)//3, p) == 1:
            continue
        cube_values = {pow(x, 3, p) for x in range(1, p)}
        types = {c: character(7+c, p) for c in cube_values}
        for ratio in sorted(cube_values - {1}):
            # ratio=lambda^3 specifies the same scale up to the rotation.
            mixed = sum(kind != types[ratio*c % p] for c, kind in types.items())
            affine_points = sum(1 + character((7+x**3)*(7+ratio*x**3), p) for x in range(p))
            infinity_points = 1 + character(ratio, p)
            trace = p+1-affine_points-infinity_points
            assert trace**2 <= 16*p
            assert 6*mixed == p + character(ratio, p) + trace
            cases += 1
    return cases

def explicit_section():
    f = Field(FIELD_PRIME)
    p = f.p
    assert f.d == 3   # Elements are represented by [a,b] for a+b*w, w^2=3.
    omega = pow(2, (p-1)//3, p)
    assert omega != 1 and (omega**2 + omega + 1) % p == 0
    square_root_two = pow(2, (p+1)//4, p)
    assert square_root_two**2 % p == 2

    rational_y = f.scalar(2*square_root_two)
    twist_y = (0, square_root_two)
    xs = [f.scalar(x) for x in (1, omega, omega**2)]
    rational = [(x, rational_y) for x in xs]
    twist = [(f.neg(x), twist_y) for x in xs]
    points = rational + twist
    assert len({x for x, _ in points}) == 6
    for (x, y) in points:
        assert pow(x[0], 6, p) == 1
        assert f.mul(y, y) == f.scalar(x[0]**3 + 7)
    assert point_sum(f, rational) is None and point_sum(f, twist) is None
    assert point_sum(f, points) is None

    # Restrict (Y-r)(Y-s) to Y^2=X^3+7 and check its norm and all six signs.
    a = [f.add(f.scalar(7), f.mul(rational_y, twist_y)), f.zero, f.zero, f.one]
    b = [f.neg(f.add(rational_y, twist_y))]
    check_norm(f, (a, b), [x for x, _ in points])
    assert [ordinate(f, (a, b), x) for x, _ in points] == [y for _, y in points]
    return {"omega": omega, "field_encoding": "[u,v] means u+v*w, w^2=3",
            "points": [[x[0], list(y)] for x, y in points], "monic_norm": "X^6-1"}



def exhibit_three_fibers(example):
    """Check all ordinate choices by conic interpolation on three full-field supports."""
    p = FIELD_PRIME
    f = Field(p)
    seed = [1, 2, 3, 4, 6]
    points = [(f.scalar(x), f.scalar(pow(x**3+7, (p+1)//4, p))) for x in seed]
    assert all(f.mul(y, y) == f.scalar(x[0]**3 + 7) for x, y in points)
    a, b = certificate(f, points)
    # Vieta on the monic sextic norm gives the last abscissa.
    last = (b[-1][0]**2 - 2*a[-2][0] - sum(seed)) % p
    last_x = f.scalar(last)
    points.append((last_x, ordinate(f, (a, b), last_x)))
    assert point_sum(f, points) is None
    check_norm(f, (a, b), [x for x, _ in points])

    cases = [(0, seed + [0]), (2, seed + [last]), (4, [x for x, _ in example["points"]])]
    records = []
    for expected, support in cases:
        assert len(set(support)) == 6
        lifts = {}
        for x in support:
            g = (x**3+7) % p
            kind = int(character(g, p) == -1)
            square = g * pow(f.d, -kind, p) % p
            root = pow(square, (p+1)//4, p)
            assert root**2 % p == square
            lifts[x] = (kind, root)
        weights = {x: {z: pow(x-z, -1, p) if z != x else 1 for z in support} for x in support}
        observed = conic_sign_count(support, lifts, weights, p, f.d)
        assert observed == expected
        records.append({"abscissae": support, "conic_lifts": observed})
    return records

def main():
    p, n = FIELD_PRIME, BASE_ORDER
    m = 2*p + 2 - n
    assert p % 12 == 7 and character(7, p) == -1
    assert pow(7, (p-1)//3, p) != 1 and character(-7, p) == 1
    t7 = p + 1 - n
    residue = t7 * pow(7, (p-1)//6, p) % p
    t49 = residue if 2*residue < p else residue-p
    assert t49**2 <= 4*p and t7**2 - t7*t49 + t49**2 == 3*p
    # E_{-7^4} and E_7 are isomorphic since their coefficient ratio is (-7)^3.
    mixed = coset_count(p, 7, t49, t7)
    total = (p-1)//6
    rational_triples = (n-1)//6
    twist_triples = (m-3)//6
    pure_base, rem_base = divmod(rational_triples-mixed, 2)
    pure_twist, rem_twist = divmod(twist_triples-mixed, 2)
    assert rem_base == rem_twist == 0 and pure_base + mixed + pure_twist == total
    fixed = 4*rational_triples*twist_triples
    example = explicit_section()
    print(json.dumps({
        "p": p, "base_order": n, "twist_order": m, "trace_E7": t7, "trace_E49": t49,
        "signed_mixed_conics_fixed_by_rotation": fixed,
        "sixth_power_cosets": {"all": total, "rational_only": pure_base, "mixed": mixed,
                               "twist_only": pure_twist, "mixed_signed_conics": 4*mixed},
        "example": example, "full_field_interpolation_checks": exhibit_three_fibers(example),
        "small_field_verification": small_field_check(),
        "relative_scales_checked_on_small_fields": relative_scale_check()
    }, indent=2))


if __name__ == "__main__":
    main()
