"""Direct finite-field census for y^2 = (7 + x^3)(7 + c*x^3).

Count each smooth curve over every prime 7 < p <= 5000, its quadratic
extension when p <= 400, and selected cubic and quartic extensions.
Compare with the traces of the j=0 elliptic factors and check the first
degree of equality using their Frobenius recurrences through degree 12.
Enumerate the marked starts at each eligible cubic or quartic scale.
Also sweep all cubed nonzero b and nonsquare cubed c at split primes up
to 211, and every nonsquare cubed c at b=7 over F_{13^3}.
For secp256k1, evaluate the marked-count recurrence in degrees 1 through 6.

Run with Python 3.8+ to print the JSON report. Use --verify FILE to
recompute the census and compare it with a saved report.
"""

import argparse
import json
from math import gcd, isqrt
from pathlib import Path


PRIME_LIMIT = 5000
EXTENSION_LIMIT = 400
RECURRENCE_LIMIT = 12
BALANCE_PRIME_LIMIT = 211
# Rows (p, n, a, b) present F_{p^n} by T^n = a*T + b. The direct counter
# verifies that T generates the full group before it uses the field.
DIRECT_EXTENSIONS = (
    (11, 3, 1, 7), (11, 4, 1, 9), (13, 3, 2, 6), (19, 4, 2, 4),
    (37, 3, 1, 2), (37, 4, 1, 17), (43, 3, 1, 20), (43, 4, 1, 9),
    (103, 3, 1, 5),
)
CONTROL_PRIME = 37
STANDARD_PRIME = 2**256 - 2**32 - 977


def primes_through(limit):
    for candidate in range(2, limit + 1):
        if all(candidate % d for d in range(2, isqrt(candidate) + 1)):
            yield candidate


def five_fourths(p):
    return 5 * pow(4, -1, p) % p


def character_table(p):
    """Tabulate the quadratic character by squaring every nonzero element."""
    chi = [-1] * p
    chi[0] = 0
    for x in range(1, p):
        chi[x * x % p] = 1
    return chi


def quadratic_field_points(p, c, chi):
    """Count the smooth curve over F_p[s]/(s^2-d), using chi_2(z)=chi(Nz)."""
    d = chi.index(-1)
    points = p * p + 2  # Each nonzero leading coefficient in F_p is square here.
    for u in range(p):
        for v in range(p):
            # (u+vs)^3 = real + imag*s
            real = u * (u*u + 3*d*v*v) % p
            imag = v * (3*u*u + d*v*v) % p
            first_norm = (7 + real)**2 - d * imag**2
            second_norm = (7 + c*real)**2 - d * (c*imag)**2
            points += chi[first_norm * second_norm % p]
    return points


def marked_counts(p, c, chi, cubes, trace):
    """Count directly on the distinct nonzero cubes indexing the starting orbits."""
    mixed = 0
    branch = 0
    for start in cubes:
        first = chi[(7 + start) % p]
        second = chi[(7 + c*start) % p]
        mixed += first * second == -1
        branch += first * second == 0
    if 6*mixed != p + chi[c] + trace - 3*branch:
        raise ArithmeticError(f"Marked count disagrees with trace at p={p}, c={c}")
    expected_branch = 2 if (-7) % p in cubes else 0
    if branch != expected_branch:
        raise ArithmeticError(f"Unexpected branch count at p={p}, c={c}")

    return branch, mixed


def curve_points(p, c, chi, x_cubes):
    # Sum on individual abscissae, including x=0. At infinity y^2=c.
    character_sum = sum(chi[(7 + u) * (7 + c*u) % p] for u in x_cubes)
    return p + character_sum + 1 + chi[c]


def elliptic_trace(p, b, chi, x_cubes):
    return -sum(chi[(u + b) % p] for u in x_cubes)


def power_traces(trace, p):
    """Power sums of the two roots of T^2 - trace*T + p."""
    previous, current = 2, trace
    traces = []
    for _ in range(RECURRENCE_LIMIT):
        traces.append(current)
        previous, current = current, trace*current - p*previous
    return traces


def check_balanced_starts(products, starts, p, n, b, c):
    """Count every product character on the given starting orbits."""
    mixed = branch = seen = 0
    for product in products:
        mixed += product == -1
        branch += product == 0
        seen += 1
    if seen != starts or branch != 2 or 2*mixed + 2 != starts:
        raise ArithmeticError(f"Marked balance fails at p={p}, n={n}, b={b}, c={c}")


def prime_marked_balance(p, chi, x_cubes):
    cubes = sorted(set(x_cubes) - {0})
    scales = [c for c in cubes if chi[c] == -1]
    starts = len(cubes)
    if starts != (p-1)//3 or 2*len(scales) != starts:
        raise ArithmeticError(f"Incomplete prime-field parameter sets at p={p}")
    for b in cubes:
        signs = [chi[(b+u) % p] for u in range(p)]
        for c in scales:
            products = (signs[u] * signs[c*u % p] for u in cubes)
            check_balanced_starts(products, starts, p, 1, b, c)
    triples = len(cubes)*len(scales)
    return [p, len(cubes), len(scales), starts, triples, triples*starts]


def direct_extension_counts(p, n, a, b):
    """Sum the sextic's own ordinate fibers over cubes in the indicated field."""
    q = p**n
    kernel = gcd(3, q-1)
    # Encode polynomial coefficients as little-endian base-p digits. On
    # multiplying by T, the top digit contributes b and a*T by reduction.
    top_place = p**(n-1)
    low_digits = [[(b*t) % p + p*((i + a*t) % p) for i in range(p)]
                  for t in range(p)]
    classes = bytearray(q)
    # Keep the ordered cubes just for the full marked-scale sweep in F_{13^3}.
    sweep_cubic_scales = (p, n) == (13, 3)
    cube_cycle = []
    element = 1
    for exponent in range(q-1):
        if not element or classes[element]:
            raise ArithmeticError(f"T is not primitive at p={p}, n={n}")
        # Bits 0 and 1 distinguish quadratic characters +1 and -1.
        # Bit 2 marks the nonzero cubes.
        classes[element] = (1 + exponent % 2) | (4 if exponent % kernel == 0 else 0)
        if sweep_cubic_scales and exponent % kernel == 0:
            cube_cycle.append(element)
        top, tail = divmod(element, top_place)
        low = tail % p
        element = (tail-low)*p + low_digits[top][low]
    if element != 1:
        raise ArithmeticError(f"T has incorrect order at p={p}, n={n}")

    char = (0, 1, -1, 0, 0, 1, -1, 0)
    cubic_balance = None
    if sweep_cubic_scales:
        # Multiplication by c=T^(3*j) sends the i-th cube to the (i+j)-th.
        if pow(7, (p-1)//3, p) == 1 or not classes[7] & 4:
            raise ArithmeticError("Seven must first become a cube in the cubic extension")
        starts = len(cube_cycle)
        signs = [char[classes[u - u%p + (u%p + 7)%p]] for u in cube_cycle]
        scales = 0
        for j, c in enumerate(cube_cycle):
            if char[classes[c]] == -1:
                products = (first * signs[(i+j) % starts] for i, first in enumerate(signs))
                check_balanced_starts(products, starts, p, n, 7, c)
                scales += 1
        if starts != (q-1)//3 or 2*scales != starts:
            raise ArithmeticError("Incomplete cubic-field scale sweep")
        cubic_balance = dict(p=p, degree=n, parameter_b=7, nonsquare_cube_scales=scales,
                             starts_per_scale=starts, scale_start_checks=scales*starts,
                             branch_starts_per_scale=2, mixed_starts_per_scale=(starts-2)//2)

    marked = []

    def points(label, c):
        # chi((7+u)(7+c*u)) = chi(c)*chi(7+u)*chi(7/c+u).
        # Adding a scalar changes only the low digit of a field element.
        offset = 7*pow(c, -1, p) % p
        shift_7 = [(i+7) % p - i for i in range(p)]
        shift_offset = [(i+offset) % p - i for i in range(p)]
        chi_c = char[classes[c]]
        eligible = kernel == 3 and c != 1 and classes[c] & 4
        total = branch = mixed = 0
        for u, membership in enumerate(classes):
            if membership & 4:
                i = u % p
                product = chi_c * char[classes[u + shift_7[i]]] * char[classes[u + shift_offset[i]]]
                total += product
                if eligible:
                    branch += product == 0
                    mixed += product == -1
        # At x=0 the quadratic character is +1. Infinity has 1+chi(c) points.
        count = q + 1 + chi_c + 1 + kernel*total
        if eligible:
            branch_cubes = sum(bool(classes[u] & 4) for u in (-7 % p, -offset % p))
            if branch != branch_cubes or branch != 2 * bool(classes[-7 % p] & 4):
                raise ArithmeticError(f"Branch cube test fails at p={p}, n={n}, c={c}")
            trace = q + 1 - count
            if 6*mixed != q + chi_c + trace - 3*branch:
                raise ArithmeticError(f"Marked trace identity fails at p={p}, n={n}, c={c}")
            marked.append([p, n, label, c, chi_c, (q-1)//3, branch, mixed, trace])
        return count

    return points("-1", p-1), points("5/4", five_fourths(p)), marked, cubic_balance


def standard_field_residues():
    p = STANDARD_PRIME
    c = five_fourths(p)
    third = (p-1)//3
    half = (p-1)//2
    cube_root = pow(c, pow(3, -1, third), p)
    sixth_root = pow(-pow(cube_root, -1, p), (p+1)//4, p)
    residues = dict(prime=p, prime_mod_3=p % 3, five_fourths=c,
                    five_fourths_to_third=pow(c, third, p),
                    minus_five_to_half=pow(-5, half, p),
                    seven_to_third=pow(7, third, p),
                    five_fourths_cube_root=cube_root,
                    minus_four_fifths_sixth_root=sixth_root)
    if (p % 3 != 1 or residues["five_fourths_to_third"] != 1 or
            residues["minus_five_to_half"] != 1 or residues["seven_to_third"] == 1
            or pow(cube_root, 3, p) != c or pow(sixth_root, 6, p)*5 % p != p-4):
        raise ArithmeticError("The standard prime failed the residue checks")
    return residues


def standard_extension_recurrence():
    """Evaluate the two certified elliptic factors in the secp256k1 corollary."""
    p = STANDARD_PRIME
    a = -238911465918039986966665730306072050093
    d = 432420386565659656852420866390673177327
    rows = []
    for n, (left, right) in enumerate(zip(power_traces(a, p)[:6], power_traces(d, p)[:6]), 1):
        q = p**n
        trace = left + right
        characters, branches, numerators = [], [], []
        for c in (p-1, five_fourths(p)):
            # The scalars lie in F_p, so their extension Euler powers can be
            # computed modulo p using the actual extension-field exponents.
            if pow(c, (q-1)//3, p) != 1:
                raise ArithmeticError(f"Ineligible standard scale in degree {n}")
            chi = pow(c, (q-1)//2, p)
            chi = -1 if chi == p-1 else chi
            branch = sum(pow(u, (q-1)//3, p) == 1 for u in (-7, -7*pow(c, -1, p)))
            if chi != (-1)**n or branch != 2*(n % 3 == 0):
                raise ArithmeticError(f"Standard scale characters disagree in degree {n}")
            characters.append(chi)
            branches.append(branch)
            numerators.append(q + chi + trace - 3*branch)
        numerator = numerators[0]
        mixed, remainder = divmod(numerator, 6)
        if numerator != numerators[1] or remainder or not 0 <= mixed <= (q-1)//3 - branches[0]:
            raise ArithmeticError(f"Invalid standard marked count in degree {n}")
        rows.append([n, trace, *characters, *branches, numerator, mixed])
    if rows[0][-1] != 19298681539552699237261830834781317975577248931048030618223889857332239299816:
        raise ArithmeticError("Degree-one recurrence disagrees with the certified marked count")
    return dict(method="Elliptic trace recurrence with extension-field residue tests",
                prime=p, ground_elliptic_traces=[a, d],
                columns=["degree", "common_sextic_trace", "chi_minus_one", "chi_five_fourths",
                         "branch_minus_one", "branch_five_fourths", "common_numerator_6M",
                         "common_nonbranch_mixed_starts"], rows=rows)


def census():
    field_rows = []
    quadratic_rows = []
    marked_rows = []
    direct_rows = []
    direct_marked_rows = []
    prime_balance_rows = []
    cubic_balance = None
    first_degree_histogram = {str(d): 0 for d in (1, 2, 3, 6)}
    equal_by_degree = [0]*RECURRENCE_LIMIT
    inert = split_cube = split_collisions = nonbranch_collisions = 0
    quadratic_collisions = quadratic_equal = quadratic_only = 0
    eligible_marked = extra_marked_equalities = 0
    for p in primes_through(PRIME_LIMIT):
        if p <= 7:
            continue
        chi = character_table(p)
        c = five_fourths(p)
        x_cubes = [pow(x, 3, p) for x in range(p)]
        n1 = curve_points(p, p-1, chi, x_cubes)
        n1_alt = curve_points(p, c, chi, x_cubes)

        common = elliptic_trace(p, 49, chi, x_cubes)
        minus = elliptic_trace(p, -2401, chi, x_cubes)
        plus = elliptic_trace(p, 4*2401*pow(5, -1, p) % p, chi, x_cubes)
        if n1 != p+1-common-minus or n1_alt != p+1-common-plus:
            raise ArithmeticError(f"Elliptic trace decomposition fails at p={p}")
        is_inert = p % 3 == 2
        is_split_cube = not is_inert and pow(c, (p-1)//3, p) == 1
        collision = is_inert or (is_split_cube and chi[p-5] == 1)
        inert += is_inert
        split_cube += is_split_cube
        split_collisions += collision and not is_inert
        if (n1 == n1_alt) != collision:
            raise ArithmeticError(f"Base-field collision criterion fails at p={p}")
        if p <= BALANCE_PRIME_LIMIT and not is_inert:
            prime_balance_rows.append(prime_marked_balance(p, chi, x_cubes))

        common_traces = power_traces(common, p)
        minus_traces = power_traces(minus, p)
        plus_traces = power_traces(plus, p)
        twist = pow(-4*pow(5, -1, p), (p-1)//6, p) if not is_inert else 1
        order = next(d for d in (1, 2, 3, 6) if pow(twist, d, p) == 1)
        equal_degrees = []
        for n, (left, right) in enumerate(zip(minus_traces, plus_traces), 1):
            if (left == right) != (n % order == 0):
                raise ArithmeticError(f"Extension collision criterion fails at p={p}, n={n}")
            if left == right:
                equal_degrees.append(n)
                equal_by_degree[n-1] += 1
        first = equal_degrees[0]
        first_degree_histogram[str(first)] += 1
        field_rows.append([p, n1, n1_alt, common, minus, plus, first])

        for direct_p, n, a, b in DIRECT_EXTENSIONS:
            if direct_p != p:
                continue
            left, right, marked, balance = direct_extension_counts(p, n, a, b)
            base = p**n + 1 - common_traces[n-1]
            if (left, right) != (base-minus_traces[n-1], base-plus_traces[n-1]):
                raise ArithmeticError(f"Direct extension count fails at p={p}, n={n}")
            direct_rows.append([p, n, a, b, first, left, right])
            direct_marked_rows.extend(marked)
            if balance is not None:
                cubic_balance = balance

        if p <= EXTENSION_LIMIT:
            n2 = quadratic_field_points(p, p-1, chi)
            n2_alt = quadratic_field_points(p, c, chi)
            # On E, the degree-two power trace of Frobenius is a_p^2 - 2p.
            base = p*p + 1 + 4*p - common*common
            if n2 != base-minus*minus or n2_alt != base-plus*plus:
                raise ArithmeticError(f"Quadratic-field decomposition fails at p={p}")
            same_quadratic_count = n2 == n2_alt
            if same_quadratic_count != (c in x_cubes):
                raise ArithmeticError(f"Quadratic-field cube criterion fails at p={p}")
            if is_inert and n2 != p*p + 1 + 4*p:
                raise ArithmeticError(f"Inert quadratic-field count fails at p={p}")
            if c in x_cubes:
                expected_residue = 10 if 7 in x_cubes else 4
                if n2 % 12 != expected_residue or n2_alt % 12 != expected_residue:
                    raise ArithmeticError(f"Quadratic-field orbit count fails at p={p}")
            quadratic_equal += same_quadratic_count
            quadratic_only += same_quadratic_count and n1 != n1_alt
            if (n1 == n1_alt and n2 == n2_alt) != collision:
                raise ArithmeticError(f"Zeta numerator criterion fails at p={p}")
            quadratic_rows.append([p, n2, n2_alt])
            quadratic_collisions += collision

        if is_split_cube:
            cubes = set(x_cubes[1:])
            if len(cubes) != (p-1)//3 or c not in cubes:
                raise ArithmeticError(f"Cube membership test fails at p={p}")
            branch, mixed = marked_counts(p, p-1, chi, cubes, p+1-n1)
            branch_alt, mixed_alt = marked_counts(p, c, chi, cubes, p+1-n1_alt)
            if branch != branch_alt or (collision and mixed != mixed_alt):
                raise ArithmeticError(f"Marked orbit comparison fails at p={p}")
            if not collision and 3*(mixed-mixed_alt) != minus + chi[p-1]:
                raise ArithmeticError(f"Quadratic twist marked-count difference fails at p={p}")
            if not branch:
                eligible_marked += 1
                if mixed == mixed_alt and not collision:
                    s = isqrt((4*p-1)//3)
                    if abs(minus) != 1 or 1+3*s*s != 4*p:
                        raise ArithmeticError(f"Exceptional marked equality fails at p={p}")
                    extra_marked_equalities += 1
            marked_rows.append([p, collision, len(cubes), branch, mixed, mixed_alt])
            nonbranch_collisions += collision and not branch

    p = CONTROL_PRIME
    control = next(row for row in field_rows if row[0] == p)
    if (pow(five_fourths(p), (p-1)//3, p) != 1 or
            pow(-5, (p-1)//2, p) != p-1 or control[1] == control[2]):
        raise ArithmeticError("The nonsquare negative control failed")
    collisions = inert + split_collisions
    split = len(field_rows) - inert
    if cubic_balance is None:
        raise ArithmeticError("Missing cubic-field marked-scale sweep")
    return dict(prime_limit_inclusive=PRIME_LIMIT,
                fp2_limit_inclusive=EXTENSION_LIMIT,
                summary=dict(primes_gt_7=len(field_rows), inert_primes=inert,
                             split_primes=split,
                             split_five_fourths_cube=split_cube,
                             split_collisions=split_collisions,
                             split_collisions_seven_noncube=nonbranch_collisions,
                             eligible_nonbranch_marked_primes=eligible_marked,
                             extra_equal_marked_counts_without_equal_zeta=extra_marked_equalities,
                             fp_collisions=collisions,
                             finite_collision_fraction=f"{collisions}/{len(field_rows)}",
                             finite_split_collision_fraction=f"{split_collisions}/{split}",
                             fp2_prime_checks=len(quadratic_rows),
                             equal_fp2_counts=quadratic_equal,
                             equal_fp2_but_distinct_fp_counts=quadratic_only,
                             equal_zeta_numerators_in_fp2_checks=quadratic_collisions,
                             recurrence_max_degree=RECURRENCE_LIMIT,
                             recurrence_prime_degree_checks=len(field_rows)*RECURRENCE_LIMIT,
                             first_equal_degree_histogram=first_degree_histogram,
                             equal_counts_by_degree=equal_by_degree,
                             direct_cubic_quartic_prime_degree_checks=len(direct_rows),
                             direct_cubic_quartic_marked_scale_checks=len(direct_marked_rows),
                             balance_prime_fields=len(prime_balance_rows),
                             balance_prime_parameter_triples=sum(row[4] for row in prime_balance_rows),
                             balance_prime_start_checks=sum(row[5] for row in prime_balance_rows),
                             balance_cubic_scales=cubic_balance["nonsquare_cube_scales"],
                             balance_cubic_start_checks=cubic_balance["scale_start_checks"]),
                fp=dict(columns=["p", "points_minus_one", "points_five_fourths",
                                 "trace_E_49", "trace_E_minus_2401", "trace_E_4_times_2401_over_5",
                                 "first_equal_degree"],
                        rows=field_rows),
                fp2=dict(columns=["p", "points_minus_one", "points_five_fourths"],
                         rows=quadratic_rows),
                direct_extensions=dict(columns=["p", "degree", "a_in_Tn_eq_aT_plus_b",
                                                "b_in_Tn_eq_aT_plus_b", "first_equal_degree",
                                                "points_minus_one", "points_five_fourths"],
                                       rows=direct_rows),
                direct_extension_marked=dict(columns=["p", "degree", "scale", "scale_mod_p",
                                                       "chi_scale", "starts", "branch_starts",
                                                       "nonbranch_mixed_starts", "sextic_trace"],
                                             rows=direct_marked_rows),
                prime_marked_balance=dict(prime_limit_inclusive=BALANCE_PRIME_LIMIT,
                                          columns=["p", "cubed_parameters_b", "nonsquare_cube_scales",
                                                   "starts_per_pair", "parameter_triples",
                                                   "scale_start_checks"], rows=prime_balance_rows),
                cubic_marked_balance=cubic_balance,
                marked=dict(columns=["p", "zeta_collision", "marked_starts", "branch_starts",
                                     "mixed_minus_one", "mixed_five_fourths"],
                            rows=marked_rows),
                negative_control_minus_five_nonsquare=p,
                standard_field_residues=standard_field_residues(),
                standard_extension_recurrence=standard_extension_recurrence())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify", type=Path, help="recompute and check saved JSON")
    args = parser.parse_args()
    report = census()
    if args.verify:
        if json.loads(args.verify.read_text()) != report:
            raise SystemExit(f"Saved census differs from recomputation: {args.verify}")
        print(json.dumps(report["summary"], sort_keys=True))
    else:
        print(json.dumps(report, indent=1))


if __name__ == "__main__":
    main()
