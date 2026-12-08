#!/usr/bin/env python3
"""Measure gaps of all ≥71 repeated strings induced by exhaustive maximal pairs.

Every repeated string extends to a maximal pair, hence the substring closure
of an exhaustive maximal-pair list enumerates all repeated strings at the same
threshold. Distinct substrings of one alignment shift both occurrence scalars
by the same amount, retaining the exact gap. This script checks those facts on
the retained dataset; null scalar coordinates are synthetic labels.
"""
import collections
import gzip
import hashlib
import json
from pathlib import Path

ROOT=Path(__file__).resolve().parent
N=0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141

def analyze(path):
    seen={}; lengths={}; source_count=0; original_gaps=set()
    with gzip.open(path,'rt') as f:
        for line in f:
            x=json.loads(line);pattern=x['pattern_bits'];start=[int(x[z]['abs_scalar_hex'],16) for z in ('left','right')]
            if any(k+len(pattern)-1>=N for k in start):
                raise ValueError('input occurrence crosses scalar wrap; normalize shifted ordering explicitly')
            gap=abs(start[1]-start[0]);original_gaps.add(gap);source_count+=1
            for i in range(len(pattern)-70):
                for end in range(i+71,len(pattern)+1):
                    p=pattern[i:end]; previous=seen.setdefault(p,gap)
                    if previous!=gap:raise ValueError('same string found with different occurrence gaps')
            lengths[gap]=len(pattern)
    gap_counts=collections.Counter(seen.values()); hist=collections.Counter(gap_counts.values())
    if len(original_gaps)!=source_count:raise ValueError('different maximal pairs share an ordinary gap')
    if set(gap_counts)!=original_gaps:raise ValueError('incomplete substring enumeration')
    for gap,count in gap_counts.items():
        length=lengths[gap];expect=(length-70)*(length-69)//2
        if count!=expect:raise ValueError('duplicate substrings or gap, triangular count not valid')
    return {'source':str(path),'source_sha256':hashlib.sha256(path.read_bytes()).hexdigest(),
            'maximal_pairs':source_count,'distinct_repeated_strings_at_least_71':len(seen),
            'distinct_nonwrap_scalar_gaps':len(gap_counts),
            'histogram_gap_to_number_of_distinct_strings':dict(sorted(hist.items())),
            'largest_gap_multiplicity':max(gap_counts.values()),
            'note':'Repeated multiplicities arise from overlapping substrings of one maximal alignment; not independent scalar events.'}

def main():
    paths={'real':ROOT/'results/comparison_standard_pairs_ge71.jsonl.gz',
           'null':ROOT/'results/null_exact/comparison_standard_pairs_ge71.jsonl.gz'}
    result={'definition':'Within each repeated bit pattern, sort actual scalar labels and use the forward non-wrap gap.',
            'formula':'For a maximal match of length L>=71, (L-70)(L-69)/2 substrings have length >=71.',
            'scope':'Complete ≥71 matched-pair search; comparison bits; null scalars are copied labels, not EC logarithms.',
            **{name:analyze(path) for name,path in paths.items()}}
    out=ROOT/'results/all_substring_scalar_gap_summary.json';out.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))
if __name__=='__main__':main()
