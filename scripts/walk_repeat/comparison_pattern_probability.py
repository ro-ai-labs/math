#!/usr/bin/env python3
"""Independent continuous-uniform comparison probability for a pattern set.

For an independent fresh walk with i.i.d. continuous coordinates, ranks of
m+1 coordinates are uniform permutations. A dynamic program counts the rank
permutations compatible with each up/down pattern. This is a null model,
not a theorem about secp256k1 points or scalar recovery. For independent
uniform F_p coordinates the only difference from the continuous model is
possible ties; their probability is bounded by binomial(m+1,2)/p.
"""
import argparse
import gzip
import json
import math
from fractions import Fraction
from pathlib import Path

P = 2**256 - 2**32 - 977

def probability(pattern):
    if not pattern or any(bit not in '01' for bit in pattern):
        raise ValueError('patterns must be nonempty binary strings')
    count=[1]
    for bit in pattern:
        prefix=[0]
        for x in count: prefix.append(prefix[-1]+x)
        if bit=='1': count=[prefix[j] for j in range(len(count)+1)]
        else: count=[prefix[-1]-prefix[j] for j in range(len(count)+1)]
    return Fraction(sum(count),math.factorial(len(pattern)+1))

def summary(path):
    with gzip.open(path,'rt') as f: patterns=sorted({json.loads(line)['pattern_bits'] for line in f})
    if not patterns: raise ValueError('empty pattern set')
    # With lexicographic sorting, a previous retained prefix is the only
    # possible prefix of this string. The corresponding events are disjoint.
    minimal=[]
    for pattern in patterns:
        if minimal and pattern.startswith(minimal[-1]): continue
        minimal.append(pattern)
    probability_union=sum((probability(s) for s in minimal),Fraction())
    max_coordinates=max(map(len,minimal))+1
    tie_bound=Fraction(max_coordinates*(max_coordinates-1)//2,P)
    return {'distinct_patterns':len(patterns),'prefix_minimal_patterns':len(minimal),
            'null_model':'independent continuous uniform coordinates; patterns fixed before an independent fresh query',
            'probability_decimal':float(probability_union),
            'mean_independent_queries_per_hit':1/float(probability_union),
            'probability_exact_numerator':str(probability_union.numerator),
            'probability_exact_denominator':str(probability_union.denominator),
            'finite_field_absolute_tie_error_bound':float(tie_bound),
            'note':'Does not establish the hit probability for secp256k1 or recover a scalar.'}

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('records',type=Path)
    ap.add_argument('--output',type=Path)
    a=ap.parse_args()
    payload=json.dumps(summary(a.records),indent=2)+'\n'
    if a.output:a.output.write_text(payload)
    else:print(payload,end='')
if __name__=='__main__':main()
