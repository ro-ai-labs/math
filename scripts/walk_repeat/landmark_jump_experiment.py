#!/usr/bin/env python3
"""Measure a fixed jump + scan window on exact pattern occurrences.

Each trial starts at an observed hit. A complete window must fit in the
component. The query checks all candidate pattern starts in [k+J-W,k+J+W].
Results are descriptive in-sample, and distinguish finding ANY hit from
identifying the immediately next hit.
"""
import argparse
import bisect
import collections
import csv
import gzip
import json
from pathlib import Path

ap=argparse.ArgumentParser(description=__doc__)
ap.add_argument('--input',required=True,type=Path)
ap.add_argument('--manifest',required=True,type=Path)
ap.add_argument('--jump',type=int,required=True)
ap.add_argument('--half-width',type=int,required=True)
ap.add_argument('--output',required=True,type=Path)
ap.add_argument('--pattern-id',type=int,default=0)
a=ap.parse_args()
if a.jump<=0 or a.half_width<0 or a.half_width>=a.jump:ap.error('require 0 <= half-width < jump')
with gzip.open(a.input,'rt') as f: data=json.load(f)
p=next(x for x in data['patterns'] if x['pattern_id']==a.pattern_id)
with a.manifest.open(newline='') as f: rows=list(csv.DictReader(f,delimiter='\t'))
spec={r['component_id']:r for r in rows}
if len(spec)!=len(rows): raise ValueError('duplicate component')
groups=collections.defaultdict(list)
N=0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
for o in p['occurrences']:
 row=spec[o['component_id']]; x=int(o['bit_offset']); scalar=int(o['abs_scalar_hex'],16)
 if x<0 or x+len(p['pattern_bits'])>int(row['bit_length']) or (int(row['start_scalar_hex'],16)+x)%N!=scalar:raise ValueError('invalid occurrence')
 groups[o['component_id']].append(x)
counts=collections.Counter(); by_walk=[]
for name, v in groups.items():
 v.sort()
 if len(v)!=len(set(v)):raise ValueError('duplicate occurrence')
 c=collections.Counter(); last=int(spec[name]['bit_length'])-len(p['pattern_bits'])
 for i,start in enumerate(v):
  lo=start+a.jump-a.half_width; hi=start+a.jump+a.half_width
  if hi>last: c['right_censored']+=1;continue
  c['eligible']+=1; j=bisect.bisect_left(v,lo); k=bisect.bisect_right(v,hi)
  if j<k:
   c['any_hit']+=1
   if j>i+1:c['hit_after_skipping']+=1
   if k-j>1:c['multiple_hits']+=1
  if i+1<len(v) and lo<=v[i+1]<=hi:c['immediate_next_hit']+=1
 counts.update(c)
 by_walk.append({'component_id':name,**dict(c)})
for key in ('eligible','right_censored','any_hit','immediate_next_hit','hit_after_skipping','multiple_hits'):
 counts[key]+=0
elig=counts['eligible']; hits=counts['any_hit']
result={'kind':data['kind'],'pattern_bits':p['pattern_bits'],'jump_steps':a.jump,'window_half_width_steps':a.half_width,
        'candidate_starts_per_window':2*a.half_width+1,'counts':dict(counts),
        'fraction_eligible_with_any_hit':hits/elig if elig else None,
        'fraction_eligible_with_immediate_next_hit':counts['immediate_next_hit']/elig if elig else None,
        'fraction_successful_windows_skipping_earlier_hits':counts['hit_after_skipping']/hits if hits else None,
        'by_component':sorted(by_walk,key=lambda x:x['component_id']),
        'caveats':['In-sample descriptive result; pattern and jump selected from real data.',
                   'The null has the same window and positional labels, but random coordinate comparisons.',
                   'Cross-component windows and identity crossings excluded.',
                   'Sequentially checking all window starts costs approximately the window width in point steps; a fixed precomputed jump costs one point addition.',
                   'A pattern hit need not identify the observed point or its scalar.']}
a.output.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:v for k,v in result.items() if k!='by_component'},indent=2))
