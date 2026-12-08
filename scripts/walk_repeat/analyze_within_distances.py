#!/usr/bin/env python3
"""Describe within-component maximal-repeat distances versus the matched null.

The >=71-bit inputs are exhaustive for that threshold. A single null and
post-hoc scans do not establish significance; repeat records may share endpoints.
"""
import argparse
import collections
import csv
import gzip
import hashlib
import json
import math
from pathlib import Path
import statistics

ROOT = Path(__file__).resolve().parent


def digest(path):
    h = hashlib.sha256()
    with path.open('rb') as f:
        for chunk in iter(lambda: f.read(1 << 20), b''):
            h.update(chunk)
    return h.hexdigest()


def load_lengths(path):
    with path.open(newline='') as f:
        rows = list(csv.DictReader(f, delimiter='\t'))
    data = {r['component_id']: int(r['bit_length']) for r in rows}
    if len(data) != len(rows):
        raise ValueError(f'duplicate component ID in {path}')
    return data


def summarize(path, lengths):
    with gzip.open(path, 'rt') as f:
        pairs = [json.loads(line) for line in f if line.strip()]
    within = []
    for r in pairs:
        a, b = r['left'], r['right']
        if a['component_id'] != b['component_id']:
            continue
        d = int(b['bit_offset']) - int(a['bit_offset'])
        name = a['component_id']
        length = int(r['length_bits'])
        if not (0 <= int(a['bit_offset']) < int(b['bit_offset']) and int(b['bit_offset'])+length <= lengths[name]):
            raise ValueError('invalid within-component occurrence')
        if r['distance_bits'] != d:
            raise ValueError('stored distance differs from offsets')
        within.append({'component': name, 'distance': d, 'length_bits': length,
                       'left_offset': int(a['bit_offset']), 'right_offset': int(b['bit_offset'])})
    if not within:
        raise ValueError('no within-component pairs')
    distances = [r['distance'] for r in within]
    counts = collections.Counter(distances)
    components = collections.Counter(r['component'] for r in within)
    ordered = sorted(within, key=lambda x: x['distance'])
    nearest = []
    for x, y in zip(ordered, ordered[1:]):
        nearest.append({'relative_gap': (y['distance']-x['distance'])/x['distance'],
                        'lower': x, 'upper': y})
    nearest.sort(key=lambda x: (x['relative_gap'], x['lower']['distance']))
    ratios = [r['distance']/(lengths[r['component']]-r['length_bits']+1) for r in within]
    ordered_ratios = sorted(ratios)
    m = len(ratios)
    triangle = lambda x: 2*x-x*x
    ks = max(max(abs(triangle(x)-i/m), abs(triangle(x)-(i-1)/m))
             for i, x in enumerate(ordered_ratios, 1))
    boundaries = [0, 0.1, 0.25, 0.5, 0.75, 1.0000001]
    return {
        'input_file': str(path.relative_to(ROOT)), 'input_sha256': digest(path),
        'input_pair_count': len(pairs), 'within_pair_count': len(within),
        'same_gap_multiplicities': {str(k): v for k,v in sorted(counts.items()) if v>1},
        'distinct_gaps': len(counts), 'gcd': math.gcd(*distances),
        'minimum': min(distances), 'maximum': max(distances),
        'median': statistics.median(distances),
        'component_counts': dict(sorted(components.items())),
        'residues_mod_2_through_64': {str(m): [sum(d % m == x for d in distances) for x in range(m)] for m in range(2, 65)},
        'nearest_sorted_relative_gap': {
            'definition': '(larger-smaller)/smaller for adjacent sorted distances; all gaps used',
            'adjacent_pairs': len(nearest), 'below_1_percent': sum(x['relative_gap'] < .01 for x in nearest),
            'below_0_1_percent': sum(x['relative_gap'] < .001 for x in nearest),
            'below_0_01_percent': sum(x['relative_gap'] < .0001 for x in nearest),
            'five_closest': nearest[:5]},
        'normalized_gap': {
            'definition': 'd/(component_bit_length - repeat_length + 1)',
            'median': statistics.median(ratios),
            'bin_edges': boundaries,
            'bin_counts': [sum(a <= x < b for x in ratios) for a,b in zip(boundaries,boundaries[1:])],
            'triangle_cdf': '2*x-x*x, for two independent uniformly positioned starts',
            'triangle_ks_descriptive': ks},
    }


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--real-manifest', type=Path, default=ROOT/'local_data/real.tsv')
    ap.add_argument('--null-manifest', type=Path, default=ROOT/'local_data/null.tsv')
    ap.add_argument('--output', type=Path, default=ROOT/'results/within_distance_audit.json')
    args = ap.parse_args()
    lengths = load_lengths(args.real_manifest)
    if lengths != load_lengths(args.null_manifest):
        raise ValueError('real and null component lengths differ')
    opportunities = {k: v*(v-1)//2 for k,v in lengths.items()}
    total = sum(opportunities.values())
    longest = sorted(lengths, key=lengths.get, reverse=True)[:3]
    out = {'scope': 'Pairwise maximal repeats >=71 comparison bits; within one continuous component only.',
           'caveats': ['Single matched null sample; no statistical significance claimed.',
                       'Pair distances are dependent when records share occurrences; modulus and gap scans are post hoc.',
                       'Triangular distribution is an independent-uniform-position heuristic, not a proven ECC repeat model.',
                       'Opportunity weights are choose(component length, 2), ignoring the small repeat-length boundary correction.',
                       'The real G-positive and G-negative components are reflection-related; the null components are independent.'],
           'length_exposure': {'three_longest_components': [{'component': k, 'bits': lengths[k],
                                  'opportunity_share': opportunities[k]/total} for k in longest],
                               'three_longest_opportunity_share': sum(opportunities[k] for k in longest)/total},
           'real': summarize(ROOT/'results/comparison_standard_pairs_ge71.jsonl.gz', lengths),
           'null': summarize(ROOT/'results/null_exact/comparison_standard_pairs_ge71.jsonl.gz', lengths)}
    for name in ('real','null'):
        data=out[name]
        count=sum(data['component_counts'].get(k,0) for k in longest)
        data['three_longest_component_pairs'] = count
        data['three_longest_component_pair_share'] = count/data['within_pair_count']
    args.output.write_text(json.dumps(out, indent=2)+'\n')
    print(f"wrote {args.output}; real {out['real']['within_pair_count']} and null {out['null']['within_pair_count']} within-component pairs")

if __name__ == '__main__':
    main()
