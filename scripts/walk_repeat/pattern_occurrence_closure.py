#!/usr/bin/env python3
"""Recover occurrences of listed patterns from an exhaustive maximal-pair list.

If P is a listed pattern and r is any further occurrence, pair r with a
known distinct occurrence of P. Their common substring maximally extends to
some recorded pair M of length >= len(P), so P appears in M and both mapped
endpoints are recovered by substring enumeration. This is exact only when
all pairwise maximal matches >= the input threshold are present and checked.
"""
import argparse
import collections
import gzip
import hashlib
import json
from pathlib import Path

N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
ap = argparse.ArgumentParser(description=__doc__)
ap.add_argument('--input',required=True,type=Path)
ap.add_argument('--output',required=True,type=Path)
ap.add_argument('--summary',required=True,type=Path)
ap.add_argument('--threshold',type=int,required=True)
a=ap.parse_args()
if a.threshold<1: ap.error('threshold must be positive')
with gzip.open(a.input,'rt') as f:
    rows=[json.loads(line) for line in f if line.strip()]
patterns=set()
for row in rows:
    p=row['pattern_bits']
    if len(p)!=row['length_bits'] or len(p)<a.threshold or set(p)-{'0','1'}:
        raise ValueError('invalid pattern')
    patterns.add(p)
lengths=sorted({len(p) for p in patterns})
occ={p:{} for p in patterns}
for row in rows:
    m=row['pattern_bits']
    for size in lengths:
        if size>len(m): break
        for shift in range(len(m)-size+1):
            p=m[shift:shift+size]
            if p not in occ: continue
            for side in ('left','right'):
                x=row[side]; offset=int(x['bit_offset'])+shift
                scalar=(int(x['abs_scalar_hex'],16)+shift)%N
                key=(x['component_id'],offset)
                candidate={'walk_id':x['walk_id'],'component_id':x['component_id'],
                           'bit_offset':offset,'abs_scalar_hex':f'{scalar:064x}'}
                old=occ[p].setdefault(key,candidate)
                if old!=candidate:raise ValueError('inconsistent endpoint scalar')
hist=collections.Counter();maxgapcount=0
with gzip.open(a.output,'wt') as out:
    for p in sorted(patterns):
        xs=sorted(occ[p].values(),key=lambda x:(int(x['abs_scalar_hex'],16),x['component_id'],x['bit_offset']))
        if len(xs)<2: raise ValueError('repeat pattern has fewer than two occurrences')
        ks=[int(x['abs_scalar_hex'],16) for x in xs]
        if len(set(ks))!=len(ks): raise ValueError('distinct occurrences share one scalar; merge input walks first')
        linear=[str(y-x) for x,y in zip(ks,ks[1:])]
        wrap=str(N-ks[-1]+ks[0])
        hist[len(xs)]+=1;maxgapcount=max(maxgapcount,len(linear))
        out.write(json.dumps({'pattern_bits':p,'length_bits':len(p),'occurrences':xs,
                              'forward_linear_gaps_decimal':linear,'wraparound_gap_decimal':wrap},separators=(',',':'))+'\n')
summary={'source':str(a.input),'source_sha256':hashlib.sha256(a.input.read_bytes()).hexdigest(),
         'threshold':a.threshold,'pattern_count':len(patterns),'maximal_pair_records':len(rows),
         'occurrence_count_histogram':dict(sorted(hist.items())),
         'total_occurrences':sum(k*v for k,v in hist.items()),'largest_number_of_linear_gaps':maxgapcount,
         'completeness_condition':'Input must contain every maximal pair at or above threshold; the program cannot certify that from the file alone.',
         'note':'Wraparound gap is reported separately. An occurrence need not be maximal for the displayed pattern.'}
a.summary.write_text(json.dumps(summary,indent=2)+'\n')
print(json.dumps(summary,indent=2))
