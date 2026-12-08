#!/usr/bin/env python3
"""Extract repeat subpatterns supported by a completed maximal-pair census.

For threshold >= source census threshold, enumerating all substrings of every
maximal pair is complete for both repeated strings and their occurrences.
Below the source census threshold, this yields only candidates whose
occurrences were exposed by longer pairs; neither pattern nor occurrence
counts are complete. No statistic here is a p-value.
"""
import argparse
import collections
import gzip
import hashlib
import json
from pathlib import Path

N=0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
ap=argparse.ArgumentParser(description=__doc__)
ap.add_argument('--input',required=True,type=Path)
ap.add_argument('--output',required=True,type=Path)
ap.add_argument('--source-threshold',type=int,required=True)
ap.add_argument('--minimum',type=int,required=True)
ap.add_argument('--maximum',type=int,required=True)
ap.add_argument('--min-occurrences',type=int,default=3)
a=ap.parse_args()
if not (1<=a.minimum<=a.maximum and a.source_threshold>0 and a.min_occurrences>=2):ap.error('invalid thresholds')
occ=collections.defaultdict(dict);row_count=0
with gzip.open(a.input,'rt') as f:
 for line in f:
  x=json.loads(line);row_count+=1;m=x['pattern_bits']
  if len(m)!=x['length_bits'] or len(m)<a.source_threshold or set(m)-{'0','1'}:raise ValueError('invalid pattern')
  for length in range(a.minimum,min(a.maximum,len(m))+1):
   for shift in range(len(m)-length+1):
    p=m[shift:shift+length]
    for sd in ('left','right'):
     z=x[sd];offset=z['bit_offset']+shift;scalar=(int(z['abs_scalar_hex'],16)+shift)%N
     key=(z['component_id'],offset)
     obj={'walk_id':z['walk_id'],'component_id':z['component_id'],'bit_offset':offset,'abs_scalar_hex':f'{scalar:064x}'}
     previous=occ[p].setdefault(key,obj)
     if previous!=obj:raise ValueError('inconsistent endpoint scalar')
counts=collections.Counter();out=[]
for pat,vs in occ.items():
 count=len(vs);counts[(len(pat),count)]+=1
 if count<a.min_occurrences:continue
 xs=sorted(vs.values(),key=lambda x:(int(x['abs_scalar_hex'],16),x['component_id'],x['bit_offset']))
 ks=[int(x['abs_scalar_hex'],16) for x in xs]
 if len(set(ks))!=len(ks):raise ValueError('duplicate scalar across components')
 out.append({'length_bits':len(pat),'pattern_bits':pat,'occurrence_count':count,'occurrences':xs,
             'forward_linear_gaps_decimal':[str(y-x) for x,y in zip(ks,ks[1:])],
             'wraparound_gap_decimal':str(N-ks[-1]+ks[0])})
out.sort(key=lambda x:(-x['length_bits'],-x['occurrence_count'],x['pattern_bits']))
result={'source':str(a.input),'source_sha256':hashlib.sha256(a.input.read_bytes()).hexdigest(),
        'source_threshold':a.source_threshold,'minimum':a.minimum,'maximum':a.maximum,
        'source_maximal_pairs':row_count,'candidate_pattern_count':len(occ),
        'occurrence_histogram_by_length':{str(k[0])+':'+str(k[1]):v for k,v in sorted(counts.items())},
        'reported_min_occurrences':a.min_occurrences,'reported_count':len(out),
        'completeness':('complete for repeated strings and occurrences provided source maximal-pair census is complete' if a.minimum>=a.source_threshold else 'candidate-derived lower bounds only; sub-threshold occurrences can be missing'),
        'clusters':out}
a.output.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:v for k,v in result.items() if k!='clusters'},indent=2))
