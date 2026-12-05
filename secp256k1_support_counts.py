"""Exact histogram of normalized conics above six distinct rational abscissae.

Run with Python 3.8+ to print the JSON report. Large-field counts use integer
arithmetic on group invariants. Small-field checks independently test conic
incidence by interpolation for every support and all ordinate signs.
"""

from collections import Counter
from decimal import Decimal, localcontext
from itertools import combinations
import json
from math import comb, prod


# SEC 2, version 2.0, section 2.4.1 (cofactor one).
FIELD_PRIME = 2**256 - 2**32 - 977
BASE_ORDER = int("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141", 16)


def exact_quotient(numerator, denominator):
    quotient, remainder = divmod(numerator, denominator)
    if remainder:
        raise ArithmeticError("expected exact division")
    return quotient


def character_e6(order, character_order):
    """Evaluate the sixth elementary symmetric function on chi(P)+chi(-P)."""
    powers = [0]
    elementary = [1]
    for k in range(1, 7):
        multiples = sum(comb(k, j) for j in range(k + 1)
                        if (k - 2 * j) % character_order == 0)
        powers.append(exact_quotient(order * multiples - 2**k, 2))
        coefficient = sum((-1)**(j - 1) * powers[j] * elementary[k - j]
                          for j in range(1, k + 1))
        elementary.append(exact_quotient(coefficient, k))
    return elementary[6]


def group_counts(order, t3, t5):
    """Count unsigned supports in one odd group, given |G|, |G[3]|, |G[5]|.

    Relative to a signed zero sum, flipped signs must themselves sum to zero
    because multiplication by two is injective. A proper nonempty flip must
    be a triple, since neither it nor its complement can have size 1 or 2.
    Its complementary triple also sums to zero. Two distinct partitions
    would have two blocks overlapping in two entries, forcing the remaining
    entries to coincide. Thus each disjoint pair gives one four-lift support,
    and all other nonempty fibers have two lifts.
    """
    if order < 1 or order % 2 == 0:
        raise ValueError("the group must have odd order")
    vertices = (order - 1) // 2
    flexes = (t3 - 1) // 2
    triples = exact_quotient(order**2 - 6 * order + 3 + 2 * t3, 12)

    # Two distinct inverse pairs |P|, |Q| have at most two completions:
    # |P+Q| and |P-Q|. Both are valid unless one vertex doubles to the other.
    # Doubling has one fixed vertex per flex and one two-cycle for every four
    # nonzero 5-torsion points. Each longer edge is counted once.
    doubling_edges = vertices - flexes - exact_quotient(t5 - 1, 4)
    shared_two = comb(vertices, 2) - doubling_edges
    degree = (order - 5) // 2
    shared_vertices = sum(count * comb(deg, 2) for count, deg in
                          ((vertices - flexes, degree), (flexes, degree + 1))
                          if count)
    disjoint = comb(triples, 2) - shared_vertices + shared_two

    # In an odd group the character orders relevant through degree six are
    # 1, 3, 5 and >6. Every order >6 gives the same six power sums as 7.
    multiplicities = {1: 1, 3: t3 - 1, 5: t5 - 1, 7: order + 1 - t3 - t5}
    signed_six = exact_quotient(sum(count * character_e6(order, j)
                                     for j, count in multiplicities.items() if count), order)
    two = exact_quotient(signed_six - 4 * disjoint, 2)
    zero = comb(vertices, 6) - two - disjoint
    if min(zero, two, disjoint) < 0:
        raise ArithmeticError("negative support count")
    return {
        "order": order, "torsion_3": t3, "torsion_5": t5,
        "abscissae": vertices, "triple_supports": triples,
        "triple_pairs_sharing_two_abscissae": shared_two,
        "disjoint_triple_pairs": disjoint, "signed_six": signed_six,
        "histogram": {0: zero, 2: two, 4: disjoint},
    }


def support_counts(p, base, twist):
    """Combine the two pure types and the mixed pairs of trisecant supports.

    Frobenius fixes one subtotal and negates the other. A mixed zero sum thus
    requires both subtotals to vanish, since the base and twist have odd order.
    """
    if base["abscissae"] + twist["abscissae"] != p:
        raise ValueError("expected a partition of the field into two nonbranch types")
    mixed_four = base["triple_supports"] * twist["triple_supports"]
    two = base["histogram"][2] + twist["histogram"][2]
    four = base["histogram"][4] + twist["histogram"][4] + mixed_four
    total = comb(p, 6)
    return {
        "total_supports": total,
        "histogram": {0: total - two - four, 2: two, 4: four},
        "mixed_four_lift_supports": mixed_four,
        "mixed_signed_conics": 4 * mixed_four,
        "total_signed_conics": 2 * two + 4 * four,
    }


def moment_choices(terms):
    """Three interpolation moments for each sign choice up to global reversal."""
    choices = terms[:1] or [(0, 0, 0)]
    for a, b, c in terms[1:]:
        choices = [(s + sign * a, t + sign * b, u + sign * c)
                   for s, t, u in choices for sign in (-1, 1)]
    return choices


def conic_sign_count(xs, lifts, differences, p, nonsquare):
    # Write ordinates in Fp[alpha], alpha^2 = nonsquare. Each y is either
    # rational or alpha times a rational number. Lagrange weights w_i make
    # degree <=3 interpolation equivalent to vanishing moments of orders 0,1.
    # A conic exists iff A(x_i) = (b+c*x_i)*y_i, deg A <= 3, for some (b,c)
    # nonzero. Its two linear conditions have determinant S0*S2 - S1^2,
    # where S_j = sum w_i*x_i^j*y_i. Six zeros force a nonzero cubic term.
    terms = [[], []]
    for x in xs:
        w = prod(differences[x][z] for z in xs) % p
        kind, root = lifts[x]
        t = w * root % p
        terms[kind].append((t, t * x % p, t * x * x % p))
    rational, twisted = map(moment_choices, terms)
    real_parts = [(s, t, u, (s * u - t * t) % p) for s, t, u in rational]
    imaginary_parts = [(s, t, u, nonsquare * (s * u - t * t) % p)
                       for s, t, u in twisted]
    hits = sum((d + e) % p == 0 and (s * w + u * v - 2 * t * z) % p == 0
               for s, t, u, d in real_parts for v, z, w, e in imaginary_parts)
    # Reversing all signs of either type preserves a zero determinant: the
    # real component stays fixed and the imaginary component changes sign.
    return hits * 2**sum(bool(part) for part in terms)


def small_curve_check(p, a, b):
    """Independently count sections on y^2=x^3+a*x+b over a small prime field."""
    if (4 * a**3 + 27 * b**2) % p == 0:
        raise ValueError("singular curve")
    roots = {y * y % p: y for y in range(1, (p + 1) // 2)}
    nonsquare = next(t for t in range(1, p) if t not in roots)
    inv_d = pow(nonsquare, -1, p)
    lifts = []
    orders, t3, t5 = [1, 1], [1, 1], [1, 1]
    for x in range(p):
        g = (x**3 + a * x + b) % p
        if g == 0:
            raise ValueError("small-field check requires odd group orders")
        kind = int(g not in roots)
        lifts.append((kind, roots[(g * inv_d if kind else g) % p]))
        orders[kind] += 2
        # Division polynomials psi_3, psi_5 (for p > 5).
        psi3 = (3 * x**4 + 6 * a * x**2 + 12 * b * x - a**2) % p
        psi4_over_4y = (x**6 + 5 * a * x**4 + 20 * b * x**3
                        - 5 * a**2 * x**2 - 4 * a * b * x - 8 * b**2 - a**3)
        psi5 = (32 * g**2 * psi4_over_4y - psi3**3) % p
        t3[kind] += 2 * (psi3 == 0)
        t5[kind] += 2 * (psi5 == 0)

    groups = [group_counts(h, s, t) for h, s, t in zip(orders, t3, t5)]
    predicted = support_counts(p, *groups)
    # A dummy 1 on the diagonal omits z=x from every Lagrange product.
    inverses = [1] + [pow(x, -1, p) for x in range(1, p)]
    differences = [[inverses[(x - z) % p] for z in range(p)] for x in range(p)]
    observed = [Counter(), Counter(), Counter()]  # rational, twist, mixed
    for xs in combinations(range(p), 6):
        kinds = {lifts[x][0] for x in xs}
        category = kinds.pop() if len(kinds) == 1 else 2
        observed[category][conic_sign_count(xs, lifts, differences, p, nonsquare)] += 1
    all_supports = sum(observed, Counter())
    if any(+observed[i] != +Counter(groups[i]["histogram"]) for i in range(2)):
        raise AssertionError("independent pure histogram differs")
    if (+all_supports != +Counter(predicted["histogram"])
            or observed[2][4] != predicted["mixed_four_lift_supports"]):
        raise AssertionError("independent all-support histogram differs")
    return {
        "p": p, "a": a, "b": b, "group_orders": orders,
        "torsion_3": t3, "torsion_5": t5, "supports_checked": comb(p, 6),
        "signed_choices_covered": 64 * comb(p, 6),
        "histogram": {lifts: all_supports[lifts] for lifts in (0, 2, 4)},
    }


def main():
    p = FIELD_PRIME
    twist_order = 2 * p + 2 - BASE_ORDER
    # psi_3=3x(x^3+28). Its four rational roots have squared ordinates
    # 7 (at zero) and -21 (at the other three), all nonsquares.
    if not (p % 3 == 1 and pow(-28, (p - 1) // 3, p) == 1
            and all(pow(c, (p - 1) // 2, p) == p - 1 for c in (7, -21))
            and BASE_ORDER % 5 and twist_order % 5):
        raise ArithmeticError("secp256k1 torsion checks failed")
    base = group_counts(BASE_ORDER, 1, 1)
    twist = group_counts(twist_order, 9, 1)
    census = support_counts(p, base, twist)
    with localcontext() as ctx:
        ctx.prec = 18
        total = Decimal(census["total_supports"])
        probabilities = {k: str(Decimal(census["histogram"][k]) / total) for k in (2, 4)}
    checks = [small_curve_check(q, a, b) for q, a, b in
              ((13, 0, 7), (13, 1, 6), (19, 0, 5), (31, 0, 7))]
    result = {
        "curve": "secp256k1", "field_prime": p,
        "parameter_source": "https://www.secg.org/sec2-v2.pdf#page=13",
        "support": "All unordered six-element subsets of F_p",
        "lift": "Normalized geometric conic, with the six actual ordinate signs",
        "base": base, "twist": twist, **census,
        "nonzero_lift_probabilities_rounded": probabilities,
        "small_field_geometric_checks": checks,
    }
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
