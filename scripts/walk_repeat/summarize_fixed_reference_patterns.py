#!/usr/bin/env python3
"""Summarize exact analyzer JSON against an explicitly heuristic iid threshold null.

The null is independent uniform *field elements*: real curve x-coordinates have
quadratic-character weighting and no independent-bit claim is made. Word
variances below nevertheless exactly include overlaps under that null model.
"""
import argparse
import json
import math

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
XG = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
Q = (P - 1 - XG) / P


def null_word_moments(pattern, n, q):
    m = len(pattern)
    windows = max(0, n - m + 1)
    prob = q ** pattern.count('1') * (1-q) ** pattern.count('0')
    variance = windows * prob * (1-prob)
    for d in range(1, min(m, windows)):
        extra = pattern[-d:]
        pair = prob * q ** extra.count('1') * (1-q) ** extra.count('0') if pattern[d:] == pattern[:-d] else 0
        variance += 2*(windows-d)*(pair-prob*prob)
    return windows*prob, variance


def summary(data):
    n=data['nbits']
    out={'nbits':n, 'ones':data['ones'], 'one_fraction':data['ones']/n,
         'iid_field_null_one_probability':Q,
         'iid_field_null_lag_match_probability':Q*Q+(1-Q)*(1-Q),
         'runs':data['runs'], 'lags':data['lags'], 'words':data['words'],
         'eight_bit_deviations':[]}
    for pattern,observed in data['words']['8']['counts'].items():
        expected,variance=null_word_moments(pattern,n,Q)
        z=(observed-expected)/math.sqrt(variance) if variance > 0 else None
        out['eight_bit_deviations'].append({'pattern':pattern,'observed':observed,'expected':expected,'z':z})
    out['eight_bit_deviations'].sort(key=lambda x: abs(x['z']) if x['z'] is not None else -1, reverse=True)
    return out


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('json_file', help='JSON from fixed_reference_patterns')
    args=parser.parse_args()
    with open(args.json_file,encoding='utf-8') as f: data=json.load(f)
    print(json.dumps(summary(data), indent=2))

if __name__ == '__main__': main()
