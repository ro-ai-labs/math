"""Reconstruct the zeta numerator of y²=(b+x³)(b+c*x³) over a prime field.

Run without arguments for the direct-count census through p=43 and the
secp256k1 samples. Use --model P B C for one numerator, --secp-samples for
the recorded standard-prime cases, or --verify to replay the saved report.
Use --secp-count N to recover the numerator of any nonsingular marked scale
at secp256k1 from its measured prime-field genus-two point count.
Use --secp-fiber to replay the explicit four-class collision at the full prime.
For any split prime, --model P B C --reference-count A N uses the measured
ground count N at (A,C) to reconstruct the target (B,C). Use --exceptional-scales
LIMIT to compare the class-number prediction with two direct ground counts per scale.
Use --ordinary-traces to compare both multiplicity formulas with direct counts in all
three cube classes at every test prime, or append prime arguments for a subset.
Numerator coefficients are in ascending powers of T, and the denominator is
(1-T)(1-pT). Integers B and C are reduced modulo P.

H=[U^(p//3)] ((1+U)(1+cU))^((p-1)//2) costs O(p) field operations per scale
and constant working storage. With --coefficient H supplied, a single model
needs O(log p) field operations after primality checking. At large primes
supply an independently obtained H. --assume-prime skips trial division for a
known prime. The standard secp256k1 field prime is recognized directly.
"""

from collections import Counter
import argparse
import json
from itertools import combinations, permutations
from math import comb, gcd, isqrt, prod
from pathlib import Path

from scale_collision_census import STANDARD_PRIME, character_table, primes_through


DEFAULT_LIMIT = 43


def data_file(filename):
    """Source checkouts keep JSON alongside the scripts; the paper bundle uses data/."""
    directory = Path(__file__).resolve().parent
    sibling = directory / filename
    return sibling if sibling.is_file() else directory / 'data' / filename


def scale_coefficient(p, c):
    """For S=(1+(1+c)U+cU²)^h, use (1+(1+c)U+cU²)S'=h(1+c+2cU)S."""
    h, j = (p - 1) // 2, p // 3
    previous, current, factorial = 0, 1, 1
    for n in range(j):
        # current = n! [U^n]S. Clearing n! leaves only one modular inversion.
        next_value = ((h-n)*(1+c)*current + n*(2*h-n+1)*c*previous) % p
        previous, current = current, next_value
        factorial = factorial * (n+1) % p
    return current * pow(factorial, -1, p) % p


def bounded_lift(p, residue, modulus, small_residue, bound):
    """Return the sole common lift in [-bound,bound]."""
    offset = (small_residue-residue) * pow(p, -1, modulus) % modulus
    period = p * modulus
    first = (residue + p*offset + bound) % period - bound
    if first > bound or first + period <= bound:
        raise ArithmeticError(f'expected one lift in [{-bound},{bound}]')
    return first


def reconstruct(p, b, c, coefficient=None):
    """Return a model's traces and numerator, assuming p is a prime greater than 7."""
    if p <= 7 or p % 6 not in (1, 5):
        raise ValueError('p must be prime and greater than 7')
    b, c = b % p, c % p
    if b == 0 or c in (0, 1):
        raise ValueError('the smooth model requires b and c nonzero and c different from 1')
    h, j = (p - 1) // 2, p // 3
    H = scale_coefficient(p, c) if coefficient is None else coefficient % p
    A = pow(b, 2*h-j, p) * H % p
    B = pow(b, j, p) * pow(c, h-j, p) * H % p
    if p % 3 == 1:
        chi = 1 if pow(c, h, p) == 1 else -1
        t1 = bounded_lift(p, (A+B) % p, 3, -1-chi, p+1)
        b_over_c = b * pow(c, -1, p) % p
        branch_cubes = int(pow(b, j, p) == 1) + int(pow(b_over_c, j, p) == 1)
        t2_mod_twelve = (10, 1, 4)[branch_cubes]
        t2_mod_p = (A*A + B*B) % p
    else:
        t1 = 0
        branch_cubes = 2  # Cubing permutes the prime field.
        t2_mod_twelve = 4
        t2_mod_p = 2*A*B % p
    t2 = bounded_lift(p, t2_mod_p, 12, t2_mod_twelve, 4*p)
    twice_middle = t1*t1 - t2
    if twice_middle % 2:
        raise ArithmeticError('Newton coefficient is not integral')
    return dict(p=p, b=b, c=c, H=H, A=A, B=B, branch_cubes=branch_cubes,
                t1=t1, t2=t2, points_fp=p+1-t1, points_fp2=p*p+1-t2,
                numerator=[1, -t1, twice_middle//2, -p*t1, p*p])


class DirectCounter:
    """Tabulate ordinate fibers by squaring every y and visit every abscissa x."""

    def __init__(self, p):
        self.p = p
        # F_{p²}=F_p[s]/(s²-d). Encode r+i*s as r+p*i.
        d = character_table(p).index(-1)
        self.roots = [0] * p
        self.roots2 = [0] * (p*p)
        self.cubes = [pow(x, 3, p) for x in range(p)]
        self.cubes2 = []
        for r in range(p):
            self.roots[r*r % p] += 1
            for i in range(p):
                self.roots2[(r*r + d*i*i) % p + p*(2*r*i % p)] += 1
                u = r*(r*r + 3*d*i*i) % p
                v = i*(3*r*r + d*i*i) % p
                # Save x³ and x⁶ to evaluate b² + b(1+c)x³ + c*x⁶.
                self.cubes2.append((u, v, (u*u + d*v*v) % p, 2*u*v % p))

    def ground_count(self, b, c):
        p = self.p
        return self.roots[c] + sum(self.roots[(b+u)*(b+c*u) % p] for u in self.cubes)

    def counts(self, b, c):
        p = self.p
        # The infinity chart is w²=c, with the same ordinate table as the affine chart.
        n1 = self.ground_count(b, c)
        linear = b*(1+c) % p
        constant = b*b % p
        n2 = self.roots2[c] + sum(
            self.roots2[(constant + linear*u + c*u2) % p + p*((linear*v + c*v2) % p)]
            for u, v, u2, v2 in self.cubes2)
        return n1, n2


def coefficient_from_count(p, a, c, points):
    """Recover H from a measured point count at a known reference model."""
    if p <= 7 or p % 6 != 1:
        raise ValueError('the reference-count formula requires a split prime p > 7')
    a, c = a % p, c % p
    if a == 0 or c in (0, 1):
        raise ValueError('the reference model requires nonzero a and c, with c different from 1')
    k = (p-1)//6
    u = pow(a, 2*k, p)
    multiplier = u*(u + pow(c, k, p)) % p
    if multiplier == 0:
        raise ValueError('this reference has zero multiplier; use a reference with a*c a noncube')
    s = p + 1 - points
    chi = 1 if pow(c, 3*k, p) == 1 else -1
    if s*s > 16*p or (s+1+chi) % 3:
        raise ValueError('the reference count violates the ground trace bound or congruence')
    return s * pow(multiplier, -1, p) % p


def noncube_ratio_second_trace(p, s):
    """Given the measured trace at a split prime p>7 and noncube c/b², lift t2."""
    residue = s*s*pow(3, -1, p) if s % 3 == 0 else -s*s
    return bounded_lift(p, residue % p, 12, 1 if s % 2 else 10, 4*p)


def second_trace_from_ground(p, s, square):
    """For split p, noncube b and c=λ³≠1, use the square class of λ."""
    if square:
        return 2*p - s*s
    quotient, remainder = divmod(s*s, 3)
    if remainder:
        raise ArithmeticError('the nonsquare-scale trace square must be divisible by 3')
    return quotient - 2*p


def secp_from_count(points):
    """Recover the marked sextic numerator from its measured base-field count."""
    p = STANDARD_PRIME
    s = p + 1 - points
    square = s % 3 != 0
    expected_residue = 4 if square else 6
    bound_squared = (4 if square else 12)*p
    if s % 12 != expected_residue or s*s > bound_squared:
        raise ValueError('count violates the residue or size bound for a marked secp256k1 scale')
    t2 = second_trace_from_ground(p, s, square)
    middle = (s*s - t2) // 2
    return dict(p=p, points_fp=points, square_scale=square, t1=s, t2=t2,
                numerator=[1, -s, middle, -p*s, p*p])


def power_sums(p, s, t2, degrees):
    """Newton power sums from the two measured traces of a genus-two curve."""
    middle = (s*s - t2) // 2
    # Newton in degree three; the quartic recurrence starts at degree four with t0=4.
    traces = [4, s, t2, s*t2 - middle*s + 3*p*s]
    for n in range(4, degrees + 1):
        traces.append(s*traces[n-1] - middle*traces[n-2] + p*s*traces[n-3] - p*p*traces[n-4])
    return traces


def check_zero_degrees(p, s, t2, square, degrees):
    """Check the power sums of a measured numerator against the zero-trace criterion."""
    traces = power_sums(p, s, t2, degrees)
    for n in range(1, degrees + 1):
        if (traces[n] == 0) != (not square and n % 6 == 3):
            raise ArithmeticError(f'zero-trace classification fails at {p=}, {s=}, {n=}')


def secp_samples():
    """Use the signed ground traces already recorded for the paper's sample scales."""
    filename = 'secp256k1_scale_counts.json'
    recorded = json.loads(data_file(filename).read_text())
    p = recorded['prime']
    if p != STANDARD_PRIME:
        raise ValueError(f'unexpected secp256k1 prime in {filename}')
    # A+B = (u²+εu)H, where u=7^((p-1)/3) is a primitive cube root
    # and ε=(λ³)^((p-1)/6)=λ^((p-1)/2) in the ground field.
    u = pow(7, (p-1)//3, p)
    if u == 1:
        raise ArithmeticError('7 must be a noncube in the secp256k1 field')
    samples = []
    for row in recorded['samples']:
        scale, c, s = row['scale'], row['cube_mod_p'], row['genus_two_trace']
        if c != pow(scale, 3, p) or p + 1 - s != row['genus_two_points']:
            raise ValueError(f'inconsistent recorded scale or ground count at λ={scale}')
        square = pow(scale, (p-1)//2, p) == 1
        epsilon = 1 if square else -1
        H = s * pow(u*u + epsilon*u, -1, p) % p
        measured_H = coefficient_from_count(p, 7, c, row['genus_two_points'])
        if measured_H != H:
            raise ArithmeticError(f'reference transfer disagrees at λ={scale}')
        model = reconstruct(p, 7, c, H)
        t2 = second_trace_from_ground(p, s, square)
        middle, remainder = divmod(s*s - t2, 2)
        numerator = [1, -s, middle, -p*s, p*p]
        from_count = secp_from_count(row['genus_two_points'])
        if (remainder or model['t1'] != s or model['t2'] != t2 or model['numerator'] != numerator
                or from_count['numerator'] != numerator or from_count['square_scale'] != square):
            raise ArithmeticError(f'ground-trace formula disagrees with reconstruction at λ={scale}')
        samples.append(dict(scale=scale, c=c, square_scale=square, recorded_ground_trace=s,
                            recovered_H=H, reconstructed_t2=model['t2'], ground_formula_t2=t2,
                            numerator=model['numerator']))
    return dict(p=p, b=7, source=filename, input_field='genus_two_trace', samples=samples)


def census(limit=DEFAULT_LIMIT):
    if limit < 11:
        raise ValueError('census limit must include at least the prime 11')
    rows, examples = [], {}
    split_strata = [0, 0, 0]
    ground_law = dict(square_scale=0, nonsquare_scale=0)
    ratio_models = 0
    transfer_scales = transfer_targets = usable_sources = zero_sources = 0
    twist_pairs = exceptional_models = 0
    zero_models = 0
    zero_degrees = 24
    for p in primes_through(limit):
        if p <= 7:
            continue
        direct = DirectCounter(p)
        ground_cubes = set(direct.cubes)
        strata = [0, 0, 0]
        exceptional_scales = []
        if p % 3 == 1:
            noncube = next(x for x in range(1, p) if x not in ground_cubes)
        for c in range(2, p):
            H = scale_coefficient(p, c)
            if p % 3 == 1:
                reference = noncube*pow(c, -1, p) % p
                measured = coefficient_from_count(p, reference, c, direct.ground_count(reference, c))
                if measured != H:
                    raise ArithmeticError(f'reference coefficient disagrees at {p=}, {c=}')
                transfer_scales += 1
            test_twists = p % 3 == 1 and c in ground_cubes and direct.roots[c] == 0
            if test_twists and H == 0:
                exceptional_scales.append(c)
            twist_traces = {}
            for b in range(1, p):
                model = reconstruct(p, b, c, measured if p % 3 == 1 else H)
                actual = direct.counts(b, c)
                if test_twists:
                    s, t2 = p + 1 - actual[0], p*p + 1 - actual[1]
                    if b not in ground_cubes:
                        if (s == 0) != (H == 0):
                            raise ArithmeticError(f'ground trace and coefficient disagree at {p=}, {b=}, {c=}')
                        twist_traces[b] = power_sums(p, s, t2, zero_degrees)
                    if H == 0:
                        expected = 4*p if b in ground_cubes else -2*p
                        if (s, t2) != (0, expected):
                            raise ArithmeticError(f'exceptional numerator fails at {p=}, {b=}, {c=}')
                        exceptional_models += 1
                if p % 3 == 1:
                    transfer_targets += 1
                    if direct.roots[c] == 0 and b*c % p in ground_cubes:
                        if actual[0] != p+1:
                            raise ArithmeticError(f'zero reference trace expected at {p=}, {b=}, {c=}')
                        zero_sources += 1
                    else:
                        if coefficient_from_count(p, b, c, actual[0]) != H:
                            raise ArithmeticError(f'coefficient recovery fails at {p=}, {b=}, {c=}')
                        usable_sources += 1
                if p % 3 == 1 and c*pow(b, -2, p) % p not in ground_cubes:
                    predicted = noncube_ratio_second_trace(p, p+1-actual[0])
                    if predicted != p*p+1-actual[1]:
                        raise ArithmeticError(f'noncube-ratio lift fails at {p=}, {b=}, {c=}')
                    ratio_models += 1
                if p % 3 == 1 and c in ground_cubes and b not in ground_cubes:
                    # Since c=λ³, c and λ have the same square class. Both
                    # traces in this check come from enumerating ordinate fibers.
                    square = direct.roots[c] == 2
                    s = p + 1 - actual[0]
                    predicted = second_trace_from_ground(p, s, square)
                    if predicted != p*p + 1 - actual[1]:
                        raise ArithmeticError(f'ground-trace formula fails at {p=}, {b=}, {c=}')
                    if p % 12 == 7:
                        check_zero_degrees(p, s, p*p + 1 - actual[1], square, zero_degrees)
                        zero_models += 1
                    ground_law['square_scale' if square else 'nonsquare_scale'] += 1
                if (model['points_fp'], model['points_fp2']) != actual:
                    raise ArithmeticError(f'direct counts {actual} disagree with {model}')
                if p % 3 == 1:
                    n = model['branch_cubes']
                    strata[n] += 1
                    label = f'split_{n}_branch_cubes'
                else:
                    label = 'inert'
                if label not in examples:
                    examples[label] = model
            for b, traces in twist_traces.items():
                other = twist_traces[b*b % p]
                for n in range(1, zero_degrees + 1):
                    agrees = traces[1] == 0 or n % 2 == 0 or n % 3 == 0
                    if (traces[n] == other[n]) != agrees:
                        raise ArithmeticError(f'twist agreement fails at {p=}, {b=}, {c=}, {n=}')
                twist_pairs += 1
        row = dict(p=p, models=(p-1)*(p-2))
        if p % 3 == 1:
            row['split_by_branch_cubes_0_1_2'] = strata
            row['exceptional_nonsquare_cubed_scales'] = exceptional_scales
            split_strata = [total+n for total, n in zip(split_strata, strata)]
        rows.append(row)
    models = sum(row['models'] for row in rows)
    return dict(prime_limit=limit, primes=len(rows), models=models, direct_point_counts=2*models,
                split_by_branch_cubes_0_1_2=split_strata, inert_models=models-sum(split_strata),
                direct_ground_trace_law=dict(models=sum(ground_law.values()), **ground_law),
                noncube_ratio_models=ratio_models,
                twist_agreement=dict(ordered_pairs=twist_pairs, degrees_per_pair=zero_degrees,
                                     recurrence_comparisons=twist_pairs*zero_degrees,
                                     exceptional_models_directly_counted=exceptional_models),
                fixed_scale_transfer=dict(scales=transfer_scales, targets=transfer_targets,
                                          usable_references=usable_sources, zero_references=zero_sources),
                zero_trace_recurrence=dict(models=zero_models, degrees_per_model=zero_degrees,
                                           comparisons=zero_models*zero_degrees),
                by_prime=rows, examples=examples)


def reduced_forms(discriminant):
    """Enumerate reduced positive definite forms, including imprimitive forms."""
    if discriminant >= 0 or discriminant % 4 not in (0, 1):
        raise ValueError('expected a negative quadratic discriminant')
    for a in range(1, isqrt(-discriminant // 3) + 1):
        for b in range(-a, a + 1):
            c, remainder = divmod(b*b - discriminant, 4*a)
            if remainder or c < a or (b < 0 and (abs(b) == a or a == c)):
                continue
            yield a, b, c


def quadratic_class_number(discriminant):
    """Proper class number, counting only primitive reduced forms."""
    return sum(gcd(a, gcd(b, c)) == 1 for a, b, c in reduced_forms(discriminant))


def six_hurwitz(n):
    """Return 6 H(-n), weighting square and hexagonal forms by their units."""
    if n <= 0 or (-n) % 4 not in (0, 1):
        return 0
    return sum(2 if a == b == c else 3 if b == 0 and a == c else 6
               for a, b, c in reduced_forms(-n))


def exceptional_scale_census(limit):
    """Compare IKO roots, equality of two direct ground counts, and the class number."""
    rows = []
    compared = evaluations = total_roots = 0
    for p in primes_through(limit):
        if p <= 7 or p % 3 != 1:
            continue
        k, h, j = (p+1)//6, p//2, p//3
        coeffs = [comb(h, k+i) * comb(h, i) % p for i in range(j+1)]
        roots = []
        for c in range(p):
            value = 0
            for coefficient in reversed(coeffs):
                value = (value*c + coefficient) % p
            if value == 0:
                roots.append(c)

        cubes = [pow(x, 3, p) for x in range(p)]
        cube_classes = set(cubes)
        b = next(x for x in range(1, p) if x not in cube_classes)
        chi = character_table(p)
        admissible = sorted(c for c in cube_classes if chi[c] == -1)
        equal_counts = []
        for c in admissible:
            # Sum the ordinate fibers for both bases, including the infinity chart.
            counts = [p+1+chi[c]+sum(chi[(a+u)*(a+c*u) % p] for u in cubes)
                      for a in (b, b*b % p)]
            if counts[0] == counts[1]:
                equal_counts.append(c)
        class_number = quadratic_class_number(-3*p) if p % 12 == 1 else None
        if roots != equal_counts or (2*len(roots) != (class_number or 0)):
            raise ArithmeticError(f'exceptional scale identity fails at {p=}')
        rows.append(dict(p=p, noncube_base=b, admissible_scales=len(admissible),
                         exceptional_scales=roots, class_number_minus_3p=class_number))
        compared += len(admissible)
        evaluations += p
        total_roots += len(roots)
    return dict(prime_limit=limit, split_primes=len(rows), field_elements_tested=evaluations,
                ground_count_pairs=compared, exceptional_scales=total_roots, by_prime=rows)


def ordinary_trace_marks(p, trace):
    """Number of normalized flex parameters, summed over endomorphism orders."""
    n = p - (trace // 2)**2
    if (p + 1 + trace) % 12 or n <= 0:
        return 0
    marks = 0
    for f in range(1, isqrt(n) + 1):
        if n % (f*f):
            continue
        disc = -(n // (f*f))
        if disc % 4 not in (0, 1):
            continue
        full_three = (f % 3 == 0)
        weight = 1 + 3*full_three
        if disc == -3:
            weight = int(full_three)
        elif disc == -4:
            # Here 3 | n = 4f², so all eight nonzero marks are rational.
            if not full_three:
                raise ArithmeticError('order of discriminant -4 requires full rational three-torsion')
            weight = 2
        marks += weight * quadratic_class_number(disc)
    return marks


def ordinary_trace_pairs(p, trace):
    """Number of inversion orbits; an odd mark count has a fixed parameter."""
    return (ordinary_trace_marks(p, trace) + 1) // 2


def ordinary_trace_primes():
    """Comparison suite for the noncube-base multiplicity theorem."""
    return [p for p in primes_through(1009) if p > 7 and p % 3 == 1] + [5011]


def branch_signature(points, p):
    """Projective equivalence invariant of six distinct rational branch points."""
    # Send (a,b,c) to (0,1,infinity). The images of the remaining three
    # points classify the configuration with this ordered triple marked.
    signatures = Counter()
    for a, b, c in permutations(points, 3):
        scale = (b-c) * pow(b-a, -1, p) % p
        rest = tuple(sorted(scale*(x-a)*pow(x-c, -1, p) % p
                            for x in points if x not in (a, b, c)))
        signatures[rest] += 1
    canonical = min(signatures)
    return canonical, signatures[canonical]


def ordinary_trace_census(primes, *, split_report=True):
    """Compare the two class sums and direct counts in all three cube classes."""
    rows = []
    for p in primes:
        if p <= 7 or p % 3 != 1 or any(p % d == 0 for d in range(2, isqrt(p)+1)):
            raise ValueError(f'{p} must be a prime > 7 congruent to 1 mod 3')
        chi = character_table(p)
        cubes = [pow(x, 3, p) for x in range(p)]
        cube_classes = set(cubes)
        base = 7 if 7 not in cube_classes else next(x for x in range(2, p) if x not in cube_classes)
        cube_base = 7 if 7 in cube_classes else 1
        bases = (base, base*base % p, cube_base)
        scales = {z*z % p for z in cubes if z}
        observed = Counter()
        fixed_trace = None
        if split_report:
            roots = {}
            for x, cube in enumerate(cubes):
                roots.setdefault(cube, []).append(x)
            signatures = {}
            stabilizers = Counter()
        for c in scales:
            inverse = pow(c, -1, p)
            if split_report and c != 1:
                key, order = branch_signature(roots[1] + roots[inverse], p)
                orbit = min(c, inverse)
                if signatures.setdefault(key, orbit) != orbit:
                    raise ArithmeticError(f'different scale orbits have equivalent branch sets at {p=}, {c=}')
                if c == orbit:
                    stabilizers[order] += 1
            if c != 1 and c <= inverse:
                # Each of these curves has two rational points at infinity.
                traces = [-1 - sum(chi[(b+z)*(b+c*z) % p] for z in cubes) for b in bases]
                if traces != [traces[0], traces[0], -2*traces[0]]:
                    raise ArithmeticError(f'cube-class transfer fails at {p=}, {c=}, {bases=}')
                observed[traces[0]] += 1
                if c == p - 1:
                    fixed_trace = traces[0]
        bound = isqrt(4*p)
        predicted = {}
        for trace in range(-bound + (bound-p-1) % 12, bound+1, 12):
            marks = ordinary_trace_marks(p, trace)
            pairs = (marks+1)//2
            n = p - (trace//2)**2
            level_six = six_hurwitz(n//9) if n % 9 == 0 else 0
            exceptional = n == 3*isqrt(n//3)**2
            fixed = (p % 12 == 1 and exceptional)
            if (fixed_trace == trace) != fixed or marks % 2 != int(fixed):
                raise ArithmeticError(f'fixed trace or mark parity fails at {p=}, {trace=}')
            if 12*pairs != six_hurwitz(n) + 3*level_six + 6*fixed - 2*exceptional:
                raise ArithmeticError(f'Hurwitz comparison fails at {p=}, {trace=}')
            if bool(pairs) != (n != 3):
                raise ArithmeticError(f'trace spectrum fails at {p=}, {trace=}')
            if pairs:
                predicted[trace] = pairs
        if dict(observed) != predicted or sum(observed.values()) != (p-1)//12:
            raise ArithmeticError(f'ordinary trace multiplicities fail at {p=}')
        row = dict(p=p, reciprocal_pairs=sum(observed.values()),
                   trace_pairs=[[s, m] for s, m in predicted.items()])
        if split_report:
            if len(signatures) != sum(observed.values()):
                raise ArithmeticError(f'reciprocal scales have inequivalent branch sets at {p=}')
            row['branch_stabilizer_orders'] = sorted([k, v] for k, v in stabilizers.items())
            if fixed_trace is not None:
                row['fixed_scale_trace'] = fixed_trace
        if base != 7:
            row['noncube_base'] = base
        rows.append(row)
    result = dict(primes=len(rows), reciprocal_pairs=sum(row['reciprocal_pairs'] for row in rows),
                  by_prime=rows)
    if split_report:
        result['split_residues_mod_12'] = [1, 7]
        result['fixed_scale_orbits'] = sum('fixed_scale_trace' in row for row in rows)
    return result


def torsion_certificate(p, linear, constant, order, prime):
    """Produce a nonidentity point of the specified prime order on the short cubic."""
    def add(left, right):
        if left is None:
            return right
        if right is None:
            return left
        x, y = left
        z, w = right
        if x == z and (y+w) % p == 0:
            return None
        if x == z:
            slope = (3*x*x+linear)*pow(2*y, -1, p) % p
        else:
            slope = (w-y)*pow(z-x, -1, p) % p
        new_x = (slope*slope-x-z) % p
        return new_x, (slope*(x-new_x)-y) % p

    def multiple(k, point):
        result = None
        for bit in bin(k)[2:]:
            result = add(result, result)
            if bit == '1':
                result = add(result, point)
        return result

    cofactor, remainder = divmod(order, prime)
    if remainder or (4*linear**3 + 27*constant**2) % p == 0:
        raise ArithmeticError('invalid torsion certificate model or cofactor')
    # The published sixteen witnesses all come from abscissae in this range.
    for seed in range(1, 100):
        rhs = (seed**3 + linear*seed + constant) % p
        root = pow(rhs, (p+1)//4, p)
        if root*root % p != rhs:
            continue
        point = multiple(cofactor, (seed, root))
        if point is None:
            continue
        if multiple(prime, point) is not None:
            raise ArithmeticError('point failed its claimed torsion relation')
        return dict(seed=seed, point=list(point))
    raise ArithmeticError('could not reproduce the published torsion witness')


def secp_trace_representatives(trace):
    """Check all four original scales and both signs of their elliptic parameters."""
    p = STANDARD_PRIME
    ell = 5669387787833452836421905244327672652059
    ell_twist = 41245443549316649091297836755593555342121
    if gcd(ell, ell_twist) != 1 or ell*ell_twist <= 2*(p+1):
        raise ArithmeticError('the congruences do not determine the orders uniquely')
    roots = [
        109904042730440589221548964271416955749536544821296527728899929331986606778162,
        28100330992895610353268285829309282551047679253508854792893402393735676496408,
        51286784131133245674839067248077691482457981267938970714659665766715226593223,
        6690519445619430338524553349067258157045532584672987232278057386166357157228,
    ]
    rows = []
    invariants = set()
    for r in roots:
        c = pow(r, 6, p)
        if c in (0, 1):
            raise ArithmeticError('singular scale')
        u = (1-c)**2 * pow(c, -1, p) % p
        cubic = ((1088000000*u-4007189136)*u+56991251112)*u-1
        if u in invariants or ((756*u-1)*cubic) % p:
            raise ArithmeticError('scale invariant is repeated or fails its polynomial')
        invariants.add(u)
        a = (pow(r, 3, p)+pow(r, -3, p)) % p
        signs = []
        for parameter in (a, -a % p):
            linear = -15-6*parameter
            constant = parameter**2+14*parameter+22
            signs.append(dict(parameter=parameter,
                              quotient=torsion_certificate(p, linear, constant, p+1+trace, ell),
                              twist=torsion_certificate(p, linear, -constant, p+1-trace, ell_twist)))
        rows.append(dict(sixth_root=r, scale=c, reciprocal=pow(c, -1, p), invariant=u, signs=signs))
    if rows[0]['scale'] != 27*pow(28, -1, p) % p:
        raise ArithmeticError('the first witness must be the scale 27/28')
    # In degree two both ground-field groups inject into the same group.
    # The two elliptic orders add to 2*(p²+1+t), and both primes are odd.
    q = p*p
    subgroup_modulus = ell*ell_twist
    residue = -(q+1) % subgroup_modulus
    step = ((-trace**2-residue)*pow(subgroup_modulus, -1, p)) % p
    modulus = p*subgroup_modulus
    t = (residue+subgroup_modulus*step+q) % modulus-q
    if modulus <= 2*q or not -q <= t <= q or t != 2*p-trace**2:
        raise ArithmeticError('the quadratic trace is not uniquely certified')
    return dict(quotient_prime=ell, twist_prime=ell_twist, classes=rows,
                quadratic_trace=t, quadratic_points=q+1-t)


def secp_cm_fiber():
    """Compute one full-prime trace fiber via the norm form x² + 3y²."""
    p = STANDARD_PRIME
    root = pow(-3, (p+1)//4, p)
    # Cornacchia's algorithm, followed by verification of the norm identity.
    previous, x = p, min(root, p-root)
    while x*x > p:
        previous, x = x, previous % x
    y = isqrt((p-x*x)//3)
    primes = [7, 17, 4525399, 579670033, 103315397945806828043]  # Certified in Lean.
    trace = -2*x
    if x*x + 3*y*y != p or prod(primes) != y or y % 3 != 1 or trace % 12 != 4:
        raise ArithmeticError('CM conductor or trace disagrees with norm computation')

    # For every nonempty subset of primes, the product of the local factors
    # divided by three is the class number of that nonmaximal order.
    local = [q-1 if q % 3 == 1 else q+1 for q in primes]
    twice_count = 0
    for size in range(1, len(primes)+1):
        for factors in combinations(local, size):
            h, remainder = divmod(prod(factors), 3)
            if remainder:
                raise ArithmeticError('nonintegral ring class number')
            twice_count += h
    count, remainder = divmod(twice_count, 2)
    if remainder or 6*count+1 != prod(a+1 for a in local):
        raise ArithmeticError('ring class sum and product disagree')
    mixed, remainder = divmod(p+1+trace, 6)
    if remainder:
        raise ArithmeticError('the marked starting-orbit count must be integral')
    return dict(p=p, trace=trace, x=x, y=y, conductor_primes=primes,
                mixed_starting_orbits=mixed, geometric_classes=count,
                representatives=secp_trace_representatives(trace),
                numerator=[1, -trace, trace*trace-p, -p*trace, p*p])


def report(limit, *, base_seven_archive=False, split_report=True):
    primes = ordinary_trace_primes()
    if not split_report:
        primes = [p for p in primes if p % 12 == 7]
    if base_seven_archive:
        # Earlier archives used the subfamily with prescribed noncube base 7.
        primes = [p for p in primes if pow(7, (p-1)//3, p) != 1]
    ordinary = ordinary_trace_census(primes, split_report=split_report)
    if not base_seven_archive:
        ordinary['bases_per_pair'] = 3
    return dict(**census(limit), secp256k1_ground_trace_law=secp_samples(),
                exceptional_scale_counts=exceptional_scale_census(limit),
                ordinary_trace_counts=ordinary,
                secp256k1_cm_fiber=secp_cm_fiber())


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--model', nargs=3, type=int, metavar=('P', 'B', 'C'))
    mode.add_argument('--verify', nargs='?', const=data_file('sextic_zeta_reconstruction.json'),
                      type=Path, metavar='REPORT', help='recompute and compare a saved report')
    mode.add_argument('--secp-count', type=int, metavar='N',
                      help='use the measured prime-field point count of a marked secp256k1 sextic')
    mode.add_argument('--secp-fiber', action='store_true',
                      help='replay the exact multiplicity and four curve representatives at the standard prime')
    mode.add_argument('--secp-samples', action='store_true', help='check the recorded secp256k1 ground traces')
    parser.add_argument('--limit', type=int, help='largest prime in the generated census (default: 43)')
    mode.add_argument('--exceptional-scales', type=int, metavar='LIMIT',
                      help='compare the class-number formula, all polynomial roots and direct twist counts')
    mode.add_argument('--ordinary-traces', nargs='*', type=int, metavar='P',
                      help='check sixth-power multiplicities at the listed primes or across the full comparison suite')
    source = parser.add_mutually_exclusive_group()
    source.add_argument('--reference-count', nargs=2, type=int, metavar=('A', 'N'),
                        help='use the measured ground count N at starting parameter A and target scale C')
    source.add_argument('--coefficient', type=int, metavar='H', help='use a supplied coefficient for this model')
    parser.add_argument('--assume-prime', action='store_true', help='trust the model prime supplied')
    args = parser.parse_args()
    if not args.model and (args.coefficient is not None or args.reference_count or args.assume_prime):
        parser.error('--reference-count, --coefficient and --assume-prime apply to --model')
    if args.limit is not None and (args.model or args.verify or args.secp_samples or args.secp_fiber or args.secp_count is not None or args.exceptional_scales is not None or args.ordinary_traces):
        parser.error('--limit applies to census generation')
    try:
        if args.model:
            p, b, c = args.model
            if (not args.assume_prime and p != STANDARD_PRIME and p > 7 and
                    any(p % d == 0 for d in range(2, isqrt(p)+1))):
                raise ValueError('p must be prime')
            coefficient = args.coefficient
            if args.reference_count:
                reference, points = args.reference_count
                coefficient = coefficient_from_count(p, reference, c, points)
            data = reconstruct(p, b, c, coefficient)
        elif args.secp_count is not None:
            data = secp_from_count(args.secp_count)
        elif args.exceptional_scales is not None:
            if args.exceptional_scales < 13:
                parser.error('--exceptional-scales requires a limit of at least 13')
            data = exceptional_scale_census(args.exceptional_scales)
        elif args.ordinary_traces is not None:
            data = ordinary_trace_census(args.ordinary_traces or ordinary_trace_primes())
        elif args.secp_fiber:
            data = secp_cm_fiber()
        elif args.secp_samples:
            data = secp_samples()
        elif args.verify:
            saved = json.loads(args.verify.read_text())
            legacy = 'bases_per_pair' not in saved['ordinary_trace_counts']
            split_report = 'split_residues_mod_12' in saved['ordinary_trace_counts']
            data = report(saved['prime_limit'], base_seven_archive=legacy, split_report=split_report)
            if data != saved:
                parser.exit(1, f'recomputed census differs from {args.verify}\n')
            small = data['direct_ground_trace_law']['models']
            samples = len(data['secp256k1_ground_trace_law']['samples'])
            witnesses = data['secp256k1_cm_fiber']['representatives']['classes']
            points = sum(2*len(row['signs']) for row in witnesses)
            ordinary = data['ordinary_trace_counts']
            exceptional = data['exceptional_scale_counts']
            print(f"Verified {data['models']} models and {data['direct_point_counts']} direct point counts. "
                  f"One reference per scale recovers {data['fixed_scale_transfer']['targets']} split-prime models. "
                  f"The noncube-ratio lift agrees in {data['noncube_ratio_models']} models. "
                  f"The marked-scale formulas agree in {small} directly counted cases "
                  f"and {samples} recorded secp256k1 samples. "
                  f"The class-number count matches {exceptional['exceptional_scales']} exceptional scales. "
                  f"All ordinary trace multiplicities match across {ordinary['reciprocal_pairs']} reciprocal orbits. "
                  f"Reproduced {points} torsion certificates for {len(witnesses)} explicit classes.")
            return
        else:
            data = report(DEFAULT_LIMIT if args.limit is None else args.limit)
    except (ValueError, KeyError, OSError, ArithmeticError) as error:
        parser.exit(1, f'{error}\n')
    print(json.dumps(data, indent=2))


if __name__ == '__main__':
    main()
