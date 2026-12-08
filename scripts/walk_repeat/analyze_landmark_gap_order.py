#!/usr/bin/env python3
"""Explore gap ordering for two G-anchored 32-bit patterns and a matched null.

Uses only successive complete gaps from the same component. Holdout excludes the
G-centered components and uses the split recorded in g-near32-cv-audit.json.
Statistics are exploratory, not a significance test; finite walks censor gaps.
"""
import collections
import gzip
import hashlib
import json
import math
from pathlib import Path
import statistics

ROOT = Path(__file__).resolve().parent / 'results' / 'selected_exact'


def holdout(name):
    return name not in ('G-positive', 'G-negative') and bool(
        hashlib.sha256(('g-landmarks-split-v1:' + name).encode()).digest()[0] & 1)


def sequences(pattern, subset):
    positions = collections.defaultdict(list)
    for occurrence in pattern['occurrences']:
        name = occurrence['component_id']
        if subset == 'holdout' and not holdout(name):
            continue
        positions[name].append(int(occurrence['bit_offset']))
    out = {}
    for name, offsets in positions.items():
        offsets.sort()
        assert len(set(offsets)) == len(offsets), name
        out[name] = [b-a for a, b in zip(offsets, offsets[1:])]
    return out


def pairs(gaps, lag):
    return [(g[i], g[i+lag]) for g in gaps.values() for i in range(len(g)-lag)]


def correlation(ps):
    if len(ps) < 2:
        return None
    a, b = zip(*ps)
    am, bm = statistics.mean(a), statistics.mean(b)
    xy = sum((x-am)*(y-bm) for x, y in ps)
    xx = sum((x-am)**2 for x in a)
    yy = sum((y-bm)**2 for y in b)
    return xy / math.sqrt(xx*yy) if xx and yy else None


def conditioned(ps, cutoff):
    result = {}
    for label, chosen in [('previous_at_or_below_cutoff', [y for x,y in ps if x<=cutoff]),
                          ('previous_above_cutoff', [y for x,y in ps if x>cutoff])]:
        result[label] = {'pairs': len(chosen),
                         'next_mean': statistics.mean(chosen) if chosen else None,
                         'next_median': statistics.median(chosen) if chosen else None,
                         'next_at_or_below_cutoff': sum(y<=cutoff for y in chosen),
                         'next_at_or_below_cutoff_fraction': sum(y<=cutoff for y in chosen)/len(chosen) if chosen else None}
    return result


def main():
    datasets = {}
    for kind in ('real', 'null'):
        with gzip.open(ROOT / f'g-near32-{kind}-summary.json.gz', 'rt') as f:
            datasets[kind] = {p['pattern_id']: p for p in json.load(f)['patterns']}
    output = {'method': 'Complete successive within-component gaps; each lag pairs only gaps in the same component. For each subset, cutoff is median previous gap in the real lag-1 pairs, used for both real and null.',
              'caveats': 'Exploratory post-selection and finite-window censoring. Lag tests and overlapping patterns entail multiple comparisons; one matched null is not a calibrated significance test. G-positive and G-negative are excluded from holdout. Long components contribute more pairs.',
              'patterns': {}}
    for offset in (0, 12):
        result = {'bits': datasets['real'][offset]['pattern_bits'], 'subsets': {}}
        for subset in ('holdout', 'all'):
            seq = {kind: sequences(datasets[kind][offset], subset) for kind in datasets}
            prev = [x for x,y in pairs(seq['real'], 1)]
            cutoff = statistics.median(prev) if prev else None
            measures = {}
            for kind, gaps in seq.items():
                measures[kind] = {'components_with_gap': sum(bool(g) for g in gaps.values()),
                                  'gap_count': sum(map(len, gaps.values())),
                                  'lag': {}, 'conditional': conditioned(pairs(gaps, 1), cutoff) if cutoff is not None else {}}
                for lag in (1, 2, 3, 5, 10):
                    ps = pairs(gaps, lag)
                    measures[kind]['lag'][str(lag)] = {'pair_count': len(ps), 'pearson': correlation(ps)}
            result['subsets'][subset] = {'conditional_cutoff': cutoff, 'datasets': measures}
        output['patterns'][str(offset)] = result
    target = ROOT / 'gap_order_analysis.json'
    target.write_text(json.dumps(output, indent=2) + '\n')
    print(target)


if __name__ == '__main__':
    main()
