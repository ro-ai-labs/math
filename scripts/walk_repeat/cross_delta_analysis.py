#!/usr/bin/env python3
"""Reproduce exact cross-component scalar-difference cluster counts.

Input files are the complete >=71 pairwise-maximal records from the matched
real/null GPU searches. A record's direction is normalized into lexical
component order; swapping sides negates its delta modulo the group order.

The close-delta statistic counts unordered *pairs of repeat records* which use
the same unordered component pair. Such clusters are expected: each delta is
(start_B - start_A) + (offset_B - offset_A) modulo n. Thresholds here are
exploratory, not p-values or claims about independent observations.
"""
import argparse
import collections
import gzip
import itertools
import json
import math
from pathlib import Path

N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
THRESHOLDS = (1_000_000, 100_000_000, 1_000_000_000)


def analyze(path):
    groups = collections.defaultdict(list)
    deltas = []
    ordered_deltas = []
    starts = {}
    flipped = 0
    with gzip.open(path, 'rt') as stream:
        for line in stream:
            record = json.loads(line)
            a, b = record['left'], record['right']
            if a['component_id'] == b['component_id']:
                continue
            for side in (a, b):
                identifier = side['component_id']
                start = int(side['start_scalar_hex'], 16)
                if identifier in starts and starts[identifier] != start:
                    raise ValueError('inconsistent component starting scalar')
                starts[identifier] = start
            delta = int(record['delta_mod_n_hex'], 16)
            direct = (int(b['abs_scalar_hex'], 16) - int(a['abs_scalar_hex'], 16)) % N
            if delta != direct:
                raise ValueError('record scalar difference mismatch')
            if a['component_id'] > b['component_id']:
                a, b = b, a
                delta = (-delta) % N
                flipped += 1
            anchor_diff = (int(b['start_scalar_hex'], 16) - int(a['start_scalar_hex'], 16)) % N
            offset_diff = b['bit_offset'] - a['bit_offset']
            if delta != (anchor_diff + offset_diff) % N:
                raise ValueError('component-anchor identity failed')
            item = {'component_a': a['component_id'], 'component_b': b['component_id'],
                    'offset_a': a['bit_offset'], 'offset_b': b['bit_offset'],
                    'offset_difference': offset_diff, 'length_bits': record['length_bits'],
                    'delta_mod_n_hex': f'{delta:064x}'}
            groups[(a['component_id'], b['component_id'])].append((delta, item))
            deltas.append(delta)
            ordered_deltas.append((delta, (a['component_id'], b['component_id'])))
    close = {str(threshold): 0 for threshold in THRESHOLDS}
    closest = None
    denominator = 0
    for pair, records in groups.items():
        denominator += len(records) * (len(records)-1) // 2
        for (x, a), (y, b) in itertools.combinations(records, 2):
            gap = min((x-y) % N, (y-x) % N)
            for threshold in THRESHOLDS:
                if gap <= threshold:
                    close[str(threshold)] += 1
            if closest is None or gap < closest['circular_delta_gap']:
                closest = {'components': list(pair), 'circular_delta_gap': gap,
                           'record_1': a, 'record_2': b}
    # Compare ALL cross-component delta records at the largest threshold,
    # including pairs drawn from different component pairs and the wrap at n.
    maximum = max(THRESHOLDS)
    ordered_deltas.sort()
    all_close = 0
    different_groups = []
    def add_close(x, y, gap):
        nonlocal all_close
        all_close += 1
        if x[1] != y[1]:
            different_groups.append({'circular_delta_gap': gap,
                                     'component_pair_1': list(x[1]),
                                     'component_pair_2': list(y[1])})
    for i, x in enumerate(ordered_deltas):
        for y in ordered_deltas[i+1:]:
            gap = y[0] - x[0]
            if gap > maximum:
                break
            add_close(x, y, gap)
    # Only a low value <= maximum and high value >= N-maximum can wrap.
    for x in ordered_deltas:
        if x[0] > maximum:
            break
        for y in reversed(ordered_deltas):
            gap = N - y[0] + x[0]
            if gap > maximum:
                break
            add_close(x, y, gap)
    g_exceptions = 0
    for exception in different_groups:
        a, b = map(set, (exception['component_pair_1'], exception['component_pair_2']))
        if len(a & b) == 1 and a ^ b == {'G-negative', 'G-positive'}:
            g_exceptions += 1
    g_distance = None
    if 'G-negative' in starts and 'G-positive' in starts:
        x, y = starts['G-negative'], starts['G-positive']
        g_distance = min((x-y) % N, (y-x) % N)
    pair_hist = collections.Counter(map(len, groups.values()))
    top = sorted(((len(v), list(k)) for k, v in groups.items()), reverse=True)[:15]
    return {
        'cross_component_records': len(deltas),
        'unique_canonical_deltas': len(set(deltas)),
        'max_delta_multiplicity': max(collections.Counter(deltas).values(), default=0),
        'canonical_order_flips': flipped,
        'distinct_component_pairs': len(groups),
        'record_count_by_component_pair_multiplicity': dict(sorted(pair_hist.items())),
        'most_frequent_component_pairs': [{'components': name, 'records': count} for count, name in top],
        'gcd_of_canonical_deltas': math.gcd(*deltas),
        'residues_mod_2_to_64': {str(m): [sum(d % m == r for d in deltas) for r in range(m)] for m in range(2, 65)},
        'same_component_pair_record_pairs': denominator,
        'same_component_pair_circular_delta_gaps_at_most': close,
        'closest_same_component_pair_example': closest,
        'all_component_pair_circular_delta_gaps_at_most_1e9': {
            'count': all_close,
            'same_component_pair': all_close - len(different_groups),
            'different_component_pair': len(different_groups),
            'different_component_pair_examples': different_groups,
            'different_pairs_with_same_other_component_and_both_g_sides': g_exceptions,
            'g_start_scalar_circular_distance': g_distance,
            'geometry': 'Same-component-pair proximity follows from fixed starting scalars plus offset differences; G-side exceptions also reflect their nearby starting scalars.'
        },
        'interpretation': 'For fixed components, delta differs from their starting-scalar difference by the offset difference; proximity is not independent of walk construction.'
    }


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--real', type=Path, required=True)
    ap.add_argument('--null', type=Path, required=True)
    ap.add_argument('--output', type=Path, required=True)
    args = ap.parse_args()
    result = {'scope': 'maximal comparison-bit pairs of length >=71; cross-component only',
              'orientation': 'lexical component order; swapped differences negated modulo n',
              'gap_definition': 'min((delta_a-delta_b) mod n, (delta_b-delta_a) mod n)',
              'caveat': 'One matched null realization, multiple post-hoc thresholds, and dependent records; counts are descriptive, not calibrated tests.',
              'real': analyze(args.real), 'null': analyze(args.null)}
    args.output.write_text(json.dumps(result, indent=2)+'\n')

if __name__ == '__main__':
    main()
