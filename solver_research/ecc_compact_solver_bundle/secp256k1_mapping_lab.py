#!/usr/bin/env python3
"""Exact experiments for secp256k1 representation research.

This is NOT a secp256k1 discrete-log solver. The only scalar-recovery
demonstration uses an explicitly exhaustive, tiny-curve parity lookup table.

Run with Python 3.10+:
    python secp256k1_mapping_lab.py
    python secp256k1_mapping_lab.py --symbolic --all-field-triples

The optional symbolic check requires SymPy. All numerical checks use only
the Python standard library. No network, external keys, or private inputs.
"""

import argparse
from collections import defaultdict
from hashlib import sha256
import json


class Curve:
    """Affine arithmetic on y^2 = x^3 + b over a prime field; None is O."""

    def __init__(self, p, b=7):
        self.p, self.b = p, b

    def contains(self, point):
        return point is None or (
            point[1] ** 2 - point[0] ** 3 - self.b
        ) % self.p == 0

    def neg(self, point):
        return None if point is None else (point[0], -point[1] % self.p)

    def add(self, left, right):
        if left is None:
            return right
        if right is None:
            return left
        p = self.p
        x, y = left
        z, t = right
        if x == z and (y + t) % p == 0:
            return None
        if left == right:
            slope = 3 * x * x * pow(2 * y, -1, p) % p
        else:
            slope = (t - y) * pow(z - x, -1, p) % p
        out_x = (slope * slope - x - z) % p
        return out_x, (slope * (x - out_x) - y) % p

    def mul(self, scalar, point):
        if scalar < 0:
            return self.mul(-scalar, self.neg(point))
        out = None
        while scalar:
            if scalar & 1:
                out = self.add(out, point)
            point = self.add(point, point)
            scalar >>= 1
        return out

    def affine_points(self):
        roots = defaultdict(list)
        for y in range(self.p):
            roots[y * y % self.p].append(y)
        return [
            (x, y)
            for x in range(self.p)
            for y in roots[(x * x * x + self.b) % self.p]
        ]


def f3(x, y, z, b=7):
    return (x*y + x*z + y*z)**2 - 4*(x+y+z)*(x*y*z+b)


def y_relation(a, c, d, b=7):
    s1, s2, s3 = a+c+d, a*c+a*d+c*d, a*c*d
    return s2*(s2+9*b)**2 - 27*(s3+b*s1)**2


def u_relation(u, v, w, b=7):
    s1, s2, s3 = u+v+w, u*v+u*w+v*w, u*v*w
    a = 432*b*b - 36*b*s1 - 18*s2
    bb = 192*b**3 - 96*b*b*s1 - 60*b*s2 + 57*s3
    c = s2*s2 - 4*s1*s3 - 64*b**3*s1 - 48*b*b*s2 + 288*b*s3
    return c**3 + bb**3*s3 + a**3*s3*s3 - 3*a*bb*c*s3


def normalized_relation(t, s, u, b=7):
    return u*((t*s-t-s)**2 - 4*t*s) - 4*b*(t+s+1)


def u_double(u, p, b=7):
    # Infinity corresponds to O or to doubling a nonidentity 2-torsion point.
    if u is None or (u+b) % p == 0:
        return None
    return u*pow(u-8*b, 3, p)*pow(64*pow(u+b, 3, p), -1, p) % p


def quotient_u(point, p):
    return None if point is None else pow(point[0], 3, p)


def recover_with_perfect_parity(curve, generator, order, point, oracle):
    """Conditional reduction. This function DOES NOT implement the oracle."""
    result = 0
    half = pow(2, -1, order)
    for bit_position in range(order.bit_length()):
        if point is None:
            return result
        bit = oracle(point)
        assert bit in (0, 1)
        result |= bit << bit_position
        if bit:
            point = curve.add(point, curve.neg(generator))
        point = curve.mul(half, point)
    assert point is None
    return result


def tiny_curve_checks(all_field_triples=False):
    curve = Curve(211)
    p, n, generator = 211, 199, (3, 33)
    points = curve.affine_points()
    assert len(points)+1 == n
    point_to_scalar = {None: 0}
    current = None
    for scalar in range(1, n):
        current = curve.add(current, generator)
        assert current not in point_to_scalar
        point_to_scalar[current] = scalar
    assert curve.add(current, generator) is None
    assert set(points) == set(point_to_scalar) - {None}

    valid_pairs = 0
    realized_y_triples = set()
    for left in points:
        assert u_double(quotient_u(left, p), p) == quotient_u(curve.add(left, left), p)
        for right in points:
            out = curve.add(left, right)
            if out is None:
                continue
            x, y, z = left[0], right[0], out[0]
            assert f3(x, y, z) % p == 0
            assert y_relation(left[1], right[1], -out[1]) % p == 0
            assert u_relation(pow(x,3,p), pow(y,3,p), pow(z,3,p)) % p == 0
            assert z != 0  # Checked, not assumed for arbitrary j=0 curves.
            invz = pow(z, -1, p)
            assert normalized_relation(x*invz % p, y*invz % p, pow(z,3,p)) % p == 0
            realized_y_triples.add((left[1], right[1], -out[1] % p))
            valid_pairs += 1

    y_values = sorted({point[1] for point in points})
    admissible_zeros = {
        (a,c,d)
        for a in y_values for c in y_values for d in y_values
        if y_relation(a,c,d) % p == 0
    }
    assert admissible_zeros == realized_y_triples

    # This exhaustive table costs O(n), and is only a toy perfect oracle.
    # It must never be confused with discovering parity from coordinates.
    toy_oracle = lambda point: point_to_scalar[point] & 1
    recovered = 0
    for point in points:
        result = recover_with_perfect_parity(curve, generator, n, point, toy_oracle)
        assert result == point_to_scalar[point]
        recovered += 1

    feature_limits = {}
    for name, feature in [
        ("x", lambda point: point[0]),
        ("x_cubed", lambda point: pow(point[0],3,p)),
    ]:
        bins = defaultdict(lambda: [0,0])
        for point in points:
            bins[feature(point)][point_to_scalar[point] & 1] += 1
        assert all(even == odd for even,odd in bins.values())
        feature_limits[name] = {
            "distinct_values": len(bins),
            "best_possible_correct_labels": sum(max(counts) for counts in bins.values()),
            "total_labels": len(points),
        }

    output = {
        "p":p, "group_order":n, "generator":generator,
        "affine_points":len(points),
        "finite_sum_ordered_pairs_checked_per_identity":valid_pairs,
        "doubling_checks":len(points),
        "admissible_y_values":len(y_values),
        "admissible_y_triples_tested":len(y_values)**3,
        "realized_y_triples":len(realized_y_triples),
        "admissible_y_false_positives":len(admissible_zeros-realized_y_triples),
        "toy_scalars_recovered_using_exhaustive_parity_table":recovered,
        "feature_only_parity_limits":feature_limits,
        "scalar_37_public_point":curve.mul(37,generator),
    }
    if all_field_triples:
        count = sum(
            y_relation(a,c,d) % p == 0
            for a in range(p) for c in range(p) for d in range(p)
        )
        output["all_field_triples_tested"] = p**3
        output["unrestricted_y_relation_zeros"] = count
        output["unrestricted_y_false_positives"] = count-len(realized_y_triples)
    return output


def secp_checks():
    p = 2**256 - 2**32 - 977
    n = int("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141",16)
    generator = (
        int("79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798",16),
        int("483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8",16),
    )
    curve = Curve(p)
    assert curve.contains(generator)
    assert curve.mul(n,generator) is None
    k = (n-1)//6
    factorization = {2:5,149:1,631:1,107361793816595537:1,
                     174723607534414371449:1,
                     341948486974166000522343609283189:1}
    product = 1
    for factor, exponent in factorization.items():
        product *= factor**exponent
    assert product == k
    assert pow(p,k,n) == 1
    assert all(pow(p,k//factor,n) != 1 for factor in factorization)
    # These modular checks assume the displayed factorization is prime.
    # --symbolic additionally runs SymPy primality checks. The published
    # embedding-degree value is cited in the companion note.

    trials = 32
    for i in range(trials):
        def synthetic_scalar(label):
            digest = sha256(f"mapping-lab/{label}/{i}".encode()).digest()
            return int.from_bytes(digest,"big") % (n-1) + 1
        left = curve.mul(synthetic_scalar("left"),generator)
        right = curve.mul(synthetic_scalar("right"),generator)
        out = curve.add(left,right)
        assert out is not None and out[0] != 0
        x,y,z = left[0],right[0],out[0]
        assert f3(x,y,z) % p == 0
        assert y_relation(left[1],right[1],-out[1]) % p == 0
        assert u_relation(pow(x,3,p),pow(y,3,p),pow(z,3,p)) % p == 0
        invz = pow(z,-1,p)
        assert normalized_relation(x*invz % p,y*invz % p,pow(z,3,p)) % p == 0
        assert u_double(quotient_u(left,p),p) == quotient_u(curve.add(left,left),p)
    return {
        "synthetic_full_size_cases_checked_per_identity":trials,
        "embedding_degree":k,
        "modular_order_checks_passed":True,
        "private_keys_recovered_from_public_points_without_oracle":0,
    }


def symbolic_checks():
    import sympy as sp
    x,y,z,u,v,w,b = sp.symbols("x y z u v w b")
    ordinary = f3(x,y,z,b)
    first_norm = sp.resultant(z**3-w,ordinary,z)
    second_norm = sp.Poly(sp.resultant(y**3-v,first_norm,y),x)
    assert all(monomial[0] % 3 == 0 for monomial,coefficient in second_norm.terms())
    elimination = sp.expand(sum(
        coefficient*u**(monomial[0]//3)
        for monomial,coefficient in second_norm.terms()
    ))
    compact = sp.expand(u_relation(u,v,w,b))
    assert sp.expand(compact-elimination) == 0
    assert sp.expand(ordinary.subs({x:z*u,y:z*v})
                     - z*normalized_relation(u,v,z**3,b)) == 0
    assert sp.Poly(compact,w).LC() == sp.expand((u-v)**6)
    prime_factors = [2,149,631,107361793816595537,
                     174723607534414371449,
                     341948486974166000522343609283189]
    assert all(sp.isprime(q) for q in prime_factors)
    return {
        "compact_u_relation_matches_exact_resultants":True,
        "u_relation_degrees":[sp.degree(compact,t) for t in (u,v,w)],
        "u_relation_total_degree":sp.Poly(compact,u,v,w).total_degree(),
        "u_relation_monomials_with_symbolic_b":len(sp.Poly(compact,u,v,w,b).terms()),
        "y_relation_degree_per_variable":int(sp.degree(y_relation(x,y,z,b),x)),
        "secp_embedding_factor_primality_checks_passed":True,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--symbolic",action="store_true")
    parser.add_argument("--all-field-triples",action="store_true")
    args = parser.parse_args()
    result = {
        "status":"verified identities and obstructions; no practical ECDLP attack found",
        "tiny_curve":tiny_curve_checks(args.all_field_triples),
        "secp256k1":secp_checks(),
    }
    if args.symbolic:
        result["symbolic"] = symbolic_checks()
    print(json.dumps(result,indent=2,default=int))


if __name__ == "__main__":
    main()
