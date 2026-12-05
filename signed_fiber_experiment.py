"""Exhaustive finite-geometry checks on fixed small fields. Uses only Python's stdlib.

Run `python3 signed_fiber_experiment.py` to print the JSON record.
The mixed-support enumeration omits branch points in both Frobenius classes.
"""

from collections import Counter, defaultdict
from functools import partial
from itertools import combinations, product
import json
from math import comb, isqrt


class Field:
    """Elements (a,b) represent a+b*w, where w^2 is a nonsquare mod p."""

    zero = (0, 0)
    one = (1, 0)

    def __init__(self, p):
        self.p = p
        self.d = next(i for i in range(2, p) if pow(i, (p - 1) // 2, p) == p - 1)

    def scalar(self, n):
        return (n % self.p, 0)

    def add(self, x, y):
        return ((x[0] + y[0]) % self.p, (x[1] + y[1]) % self.p)

    def neg(self, x):
        return (-x[0] % self.p, -x[1] % self.p)

    def sub(self, x, y):
        return self.add(x, self.neg(y))

    def mul(self, x, y):
        a, b = x
        c, e = y
        return ((a*c + self.d*b*e) % self.p, (a*e + b*c) % self.p)

    def div(self, x, y):
        a, b = y
        inv = pow((a*a - self.d*b*b) % self.p, -1, self.p)
        return self.mul(x, (a*inv, -b*inv))


def negative(f, point):
    return None if point is None else (point[0], f.neg(point[1]))


def add_points(f, first, second):
    if first is None:
        return second
    if second is None:
        return first
    x, y = first
    u, v = second
    if u == x:
        if f.add(y, v) == f.zero:
            return None
        slope = f.div(f.mul(f.scalar(3), f.mul(x, x)), f.add(y, y))
    else:
        slope = f.div(f.sub(v, y), f.sub(u, x))
    z = f.sub(f.sub(f.mul(slope, slope), x), u)
    return z, f.sub(f.mul(slope, f.sub(x, z)), y)


def point_sum(f, points):
    total = None
    for point in points:
        total = add_points(f, total, point)
    return total


def x_fibers(f):
    """One signed representative per nonbranch x, and all rational branch points."""
    rational, anti, branch = [], [], []
    roots = {v*v % f.p: v for v in range(1, (f.p + 1) // 2)}
    for x in range(f.p):
        x_value = f.scalar(x)
        g = (x**3 + 7) % f.p
        if g == 0:
            branch.append((x_value, f.zero))
        elif g in roots:
            rational.append((x_value, f.scalar(roots[g])))
        else:
            v = roots[g * pow(f.d, -1, f.p) % f.p]
            anti.append((x_value, (0, v)))
    return rational, anti, branch


def signed_choices(f, support):
    return product(*[(point, negative(f, point)) for point in support])


def solve_square(f, rows):
    """Solve an augmented square linear system, or return None for singular input."""
    n = len(rows)
    rows = [list(row) for row in rows]
    for i in range(n):
        pivot = next((j for j in range(i, n) if rows[j][i] != f.zero), None)
        if pivot is None:
            return None
        rows[i], rows[pivot] = rows[pivot], rows[i]
        rows[i] = [f.div(value, rows[i][i]) for value in rows[i]]
        for j in range(n):
            if i != j and rows[j][i] != f.zero:
                coeff = rows[j][i]
                rows[j] = [f.sub(a, f.mul(coeff, b)) for a, b in zip(rows[j], rows[i])]
    return [row[-1] for row in rows]


def certificate(f, points):
    """Fit A+B*Y through 3 or 5 points, using no target or group addition."""
    rows = []
    for x, y in points:
        x2 = f.mul(x, x)
        if len(points) == 3:
            rows.append([f.one, x, y, f.neg(x2)])
        else:
            rows.append([f.one, x, x2, y, f.mul(x, y), f.neg(f.mul(x2, x))])
    coeff = solve_square(f, rows)
    if coeff is None:
        return None
    deg = (len(points) + 1) // 2
    return coeff[:deg] + [f.one], coeff[deg:]


def evaluate(f, coeff, x):
    value = f.zero
    for c in reversed(coeff):
        value = f.add(f.mul(value, x), c)
    return value


def ordinate(f, ab, x):
    a, b = ab
    return f.neg(f.div(evaluate(f, a, x), evaluate(f, b, x)))


def check_norm(f, ab, xs):
    # Both sides have degree len(xs). More distinct evaluations certify equality.
    a, b = ab
    for i in range(len(xs) + 1):
        x = f.scalar(i)
        ax, bx = evaluate(f, a, x), evaluate(f, b, x)
        norm = f.sub(f.mul(ax, ax), f.mul(f.scalar(i**3 + 7), f.mul(bx, bx)))
        expected = f.one
        for root in xs:
            expected = f.mul(expected, f.sub(x, root))
        assert norm == expected


def line(f, p, q):
    slope = f.div(f.sub(q[1], p[1]), f.sub(q[0], p[0]))
    return slope, f.sub(p[1], f.mul(slope, p[0]))


def triple_line(f, points):
    m, c = line(f, points[0], points[1])
    x, y = points[2]
    return (m, c) if y == f.add(f.mul(m, x), c) else None


def reducible(f, points, ab):
    # A line component must contain three points of the degree-six divisor.
    # Test all ten unordered 3+3 partitions and multiply the two affine lines.
    for pair in combinations(range(1, 6), 2):
        triple = (0, *pair)
        l1 = triple_line(f, [points[i] for i in triple])
        if l1 is None:
            continue
        l2 = triple_line(f, [points[i] for i in range(6) if i not in triple])
        if l2 is None:
            continue
        (m, c), (n, e) = l1, l2
        a = [f.add(f.scalar(7), f.mul(c, e)), f.add(f.mul(m, e), f.mul(n, c)), f.mul(m, n), f.one]
        b = [f.neg(f.add(c, e)), f.neg(f.add(m, n))]
        assert ab == (a, b)
        return True
    return False


def pure_parts(f, points, count):
    parts = defaultdict(list)
    for support in combinations(points, count):
        for signed in signed_choices(f, support):
            parts[point_sum(f, signed)].append(signed)
    return parts


def signed_subset_counts(representatives, zero, opposite, add):
    """Coefficients of the product of 1+z([P]+[-P]), through degree four."""
    counts = [Counter() for _ in range(5)]
    counts[0][zero] = 1
    for positive in representatives:
        negative_point = opposite(positive)
        for n in range(4, 0, -1):
            for old_sum, multiplicity in counts[n-1].items():
                counts[n][add(old_sum, positive)] += multiplicity
                counts[n][add(old_sum, negative_point)] += multiplicity
    return counts


def quadruple_formula(h, d, u, t, in_double, in_fourfold):
    # Coefficients at T of the five power-sum products in 24 e_4.
    p1_fourth = h**3 - 4*h*h*d + 6*h*d*d - 3*d**3
    p1_squared_p2 = (h-2*d)*(2*h-2*d) + d*(u+h-2*d)
    p2_squared = d*(3*h-4*d)*in_double
    p1_p3 = 4*h-3*d-d*t
    p4 = u*in_fourfold + 4*d*in_double
    result, remainder = divmod(p1_fourth - 6*p1_squared_p2 + 3*p2_squared + 8*p1_p3 - 6*p4, 24)
    assert remainder == 0
    return result


def group_counts(representatives, nonzero_two_torsion, zero, opposite, add):
    points = [zero, *nonzero_two_torsion, *representatives, *map(opposite, representatives)]
    doubles = [add(q, q) for q in points]
    fourfold = [add(q, q) for q in doubles]
    h, d = len(points), 1 + len(nonzero_two_torsion)
    u = fourfold.count(zero)
    t = sum(q2 == opposite(q) for q, q2 in zip(points, doubles))
    counts = signed_subset_counts(representatives, zero, opposite, add)
    b, rem = divmod((h-d)*(h-2*d) - 3*(h-u) + 2*(t-1), 6)
    assert rem == 0 and b == counts[3][zero]
    per_t = []
    for target in nonzero_two_torsion:
        in_double, in_fourfold = target in doubles, target in fourfold
        a = (h-d-d*in_double) // 2
        c = quadruple_formula(h, d, u, t, in_double, in_fourfold)
        assert (a, b, c) == tuple(counts[k][target] for k in (2, 3, 4))
        per_t.append(dict(T=target, in_2G=in_double, in_4G=in_fourfold, A=a, C=c))
    return dict(h=h, d=d, u=u, t=t, B=b, nonzero_two_torsion=per_t)


def mixed_formulas(base, twist):
    b1, b2 = base['B'], twist['B']
    quartics = quintics = irreducibles = 0
    for left, right in zip(base['nonzero_two_torsion'], twist['nonzero_two_torsion']):
        assert left['T'] == right['T']
        a1, a2, c1, c2 = left['A'], right['A'], left['C'], right['C']
        quartics += a1*a2
        quintics += a1*b2 + b1*a2
        irreducibles += a1*c2 + b1*b2 + c1*a2
    return dict(mixed_degree_four=quartics, mixed_degree_five=quintics,
                reducible_mixed_sextics=b1*b2, irreducible_mixed_sextics=irreducibles)


def count_formula_census(mixed):
    exhaustive = {record['p']: record for record in mixed}
    records = []
    for p in range(11, 74):
        if any(p % k == 0 for k in range(2, isqrt(p) + 1)):
            continue
        f = Field(p)
        rational, anti, branch = x_fibers(f)
        args = (branch, None, partial(negative, f), partial(add_points, f))
        base, twist = [group_counts(reps, *args) for reps in (rational, anti)]
        counts = mixed_formulas(base, twist)
        if p in exhaustive:
            observed = {4: Counter(), 5: Counter(), 6: Counter()}
            for row in exhaustive[p]['rows']:
                observed[row['degree']].update(row['zero_sum_counts'])
            assert counts == dict(mixed_degree_four=sum(observed[4].values()),
                                  mixed_degree_five=sum(observed[5].values()),
                                  reducible_mixed_sextics=observed[6]['identity_two_lines'],
                                  irreducible_mixed_sextics=observed[6]['nonzero_2_torsion_irreducible'])
            assert sum(observed[6].values()) == counts['reducible_mixed_sextics'] + counts['irreducible_mixed_sextics']
        records.append(dict(p=p, base=base, twist=twist, counts=counts,
                            checked_against_mixed_census=p in exhaustive))
    return records


def abstract_group_control():
    # In Z/2 x Z/8, the divisibility indicators vary within the same group.
    zero = (0, 0)
    points = list(product(range(2), range(8)))

    def opposite(q):
        return (q[0], -q[1] % 8)

    def add(q, r):
        return ((q[0]+r[0]) % 2, (q[1]+r[1]) % 8)

    reps = [q for q in points if q < opposite(q)]
    torsion = [q for q in points if q != zero and q == opposite(q)]
    return group_counts(reps, torsion, zero, opposite, add)


def mixed_census(p):
    f = Field(p)
    rational, anti, branch = x_fibers(f)
    rat_parts = {m: pure_parts(f, rational, m) for m in range(1, 6)}
    anti_parts = {m: pure_parts(f, anti, m) for m in range(1, 6)}
    rows = []
    examples = {}
    for n in (4, 5, 6):
        for m in range(1, n):
            counts = Counter()
            for total, rparts in rat_parts[m].items():
                aparts = anti_parts[n-m].get(negative(f, total), [])
                if aparts:
                    assert total is None or total in branch
                for rp, ap in product(rparts, aparts):
                    pts = rp + ap
                    # Also sum all points in mixed order in the full quadratic field.
                    assert point_sum(f, (rp[0], *ap, *rp[1:])) is None
                    category = 'identity' if total is None else 'nonzero_2_torsion'
                    if total is None:
                        assert n == 6 and m == 3
                        assert triple_line(f, rp) is not None and triple_line(f, ap) is not None
                    if n == 6:
                        ab = certificate(f, pts[:5])
                        assert ab is not None
                        xs = [x for x, y in pts]
                        assert [ordinate(f, ab, x) for x in xs] == [y for x, y in pts]
                        check_norm(f, ab, xs)
                        split = reducible(f, pts, ab)
                        assert total is not None or split
                        category += '_two_lines' if split else '_irreducible'
                    counts[category] += 1
                    key = f'{n}_{m}_{category}'
                    if key not in examples:
                        examples[key] = {'points': pts, 'rational_partial_sum': total}
                        if n == 6:
                            examples[key]['A_and_B_ascending'] = ab
            population = comb(len(rational), m)*comb(len(anti), n-m)*2**n
            rows.append(dict(degree=n, rational_points=m, signed_configurations=population,
                             zero_sum_counts=dict(sorted(counts.items()))))
    return dict(p=p, nonsquare=f.d, rational_x=len(rational), antirational_x=len(anti),
                nonidentity_rational_2_torsion=len(branch), rows=rows, examples=examples)


def sign_census(p, k):
    f = Field(p)
    rational, _, branch = x_fibers(f)
    targets = [None, *branch, *rational, *(negative(f, pt) for pt in rational)]
    uniform, planted = Counter(), Counter()
    uniform_out, planted_out = Counter(), Counter()
    norm_checks = 0
    for support in combinations(rational, k):
        xs = [pt[0] for pt in support]
        fibers = defaultdict(set)
        recovered = defaultdict(set)
        for signed in signed_choices(f, support):
            target = point_sum(f, signed)
            fibers[target].add(signed)
            ab = certificate(f, signed)
            if ab is None:
                assert target is None
                continue
            # Vieta gives the remaining abscissa directly from the two leading
            # norm coefficients. The odd chart coefficient is constant or linear.
            a, b = ab
            anchor_x = f.sub(f.mul(b[-1], b[-1]), f.add(a[-2], a[-2]))
            for x in xs:
                anchor_x = f.sub(anchor_x, x)
            assert target is not None and anchor_x == target[0]
            if anchor_x in xs:
                continue
            check_norm(f, ab, [*xs, anchor_x])
            anchor = (anchor_x, f.neg(ordinate(f, ab, anchor_x)))
            rec = tuple((x, ordinate(f, ab, x)) for x in xs)
            assert rec == signed and target == anchor
            recovered[anchor].add(rec)
            norm_checks += 1
        for target in targets:
            fiber = fibers[target]
            size = len(fiber)
            if target is None or target[0] in xs:
                why = 'infinity' if target is None else 'repeated_anchor_x'
                uniform_out[why] += 1
                planted_out[why] += size
            else:
                assert recovered[target] == fiber
                uniform[size] += 1
                if size:
                    planted[size] += size
    nsupports = comb(len(rational), k)
    assert sum(uniform.values()) + sum(uniform_out.values()) == nsupports * len(targets)
    assert sum(planted.values()) + sum(planted_out.values()) == nsupports * 2**k
    assert norm_checks == sum(planted.values())
    return dict(p=p, k=k, group_order=len(targets), supports=nsupports,
                independent_outside=dict(uniform_out), planted_outside=dict(planted_out),
                independent_admissible_histogram=dict(sorted(uniform.items())),
                planted_admissible_histogram=dict(sorted(planted.items())),
                certificates_reconstructed=norm_checks)


def line_census():
    """Count lines directly, independently of the exhaustive mixed census."""
    rows = []
    for p in range(11, 212):
        if any(p % d == 0 for d in range(2, isqrt(p) + 1)):
            continue
        f = Field(p)
        rational, anti, branch = x_fibers(f)
        if branch:
            continue
        groups = []
        for component, representatives in enumerate((rational, anti)):
            points = [pt for base in representatives for pt in (base, negative(f, base))]
            h = 1 + len(points)
            flex = {pt for pt in points if add_points(f, pt, pt) == negative(f, pt)}
            t = 1 + len(flex)
            # Use coordinates (x,v), with y=v or y=w*v according to type.
            # For fixed slope, count points on each of the p intercepts.
            lines = 0
            through = Counter()
            for m in range(p):
                intercepts = [(y[component] - m*x[0]) % p for x, y in points]
                counts = Counter(intercepts)
                lines += sum(value == 3 for value in counts.values())
                through.update(pt for pt, c in zip(points, intercepts) if counts[c] == 3)
            formula, remainder = divmod(h*h - 6*h + 3 + 2*t, 6)
            assert remainder == 0 and lines == formula
            for pt in points:
                assert through[pt] == (h - 5) // 2 + (pt in flex)
            histogram = Counter(through[pt] for pt in points)
            groups.append(dict(order=h, three_torsion_order=t, three_point_lines=lines,
                               lines_through_point_histogram=dict(sorted(histogram.items()))))
        base, twist = groups
        assert base['order'] + twist['order'] == 2*(p + 1)
        rows.append(dict(p=p, base=base, twist=twist,
                         line_pairs=base['three_point_lines'] * twist['three_point_lines']))
    return rows


def main():
    mixed = [mixed_census(p) for p in (11, 13, 17, 19)]
    results = {
        'curve': 'y^2=x^3+7',
        'mixed_population': 'Unordered distinct base-field x; branch points excluded; both rational and Frobenius-negated nonrational points present; each sign configuration counted once, with no anchor distinguished.',
        'example_encoding': 'Coordinates in F_p[w] are [a,b] for a+b*w. Each point is [x,y]. null denotes infinity.',
        'mixed': mixed,
        'count_formula_population': 'All primes 7 < p <= 73. On each base and twist group, process every signed nonbranch abscissa once to count subsets of up to four distinct abscissae by their actual group sum. Compare at every common 2-torsion point with the stated formulas. The resulting mixed counts are also checked against the full sextic census where indicated.',
        'count_formula_census': count_formula_census(mixed),
        'abstract_group_control_Z2_x_Z8': abstract_group_control(),
        'line_population': 'All primes 7 < p <= 211 with no rational nonidentity 2-torsion on E. Each nonvertical affine line in (x,v) is examined for each of the two models y=v and y=w*v. Count lines containing three distinct points. The last column is the product of those two direct counts. Large-field sextics are not enumerated.',
        'line_census': line_census(),
        'sign_population': 'Uniform support of k nonbranch rational abscissae. Independent law crosses each support with every point of E(F_p), including infinity. Planted law crosses the same support with each of 2^k sign tuples and takes its sum. Histograms report unnormalized counts after excluding infinity and repeated anchor x; outside counts are separate.',
        'sign_fibers': [sign_census(p, k) for p in (17, 31) for k in (3, 5)]}
    print(json.dumps(results, indent=2))


if __name__ == '__main__':
    main()
