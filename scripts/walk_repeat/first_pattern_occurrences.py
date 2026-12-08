#!/usr/bin/env python3
"""Find a pattern's first occurrences in one packed fixed-G comparison stream."""
import argparse
import collections
import csv
import json
import math
import mmap
from pathlib import Path
import statistics

ap=argparse.ArgumentParser(description=__doc__)
ap.add_argument('--bits',type=Path,required=True)
ap.add_argument('--bit-length',type=int,required=True)
ap.add_argument('--pattern',required=True)
ap.add_argument('--start-offset',type=int,default=0)
ap.add_argument('--subsequent',type=int,default=100)
ap.add_argument('--csv',type=Path,required=True)
ap.add_argument('--summary',type=Path,required=True)
a=ap.parse_args()
if not a.pattern or any(c not in '01' for c in a.pattern) or a.start_offset<0 or a.subsequent<1:ap.error('invalid pattern, start, or count')
length=len(a.pattern);target=int(a.pattern,2);mask=(1<<length)-1
hits=[]
with a.bits.open('rb') as f, mmap.mmap(f.fileno(),0,access=mmap.ACCESS_READ) as data:
 if len(data)*8<a.bit_length or a.start_offset+length>a.bit_length:raise ValueError('invalid length or start')
 word=0
 for i in range(a.start_offset,a.bit_length):
  word=((word<<1)|((data[i>>3]>>(7-(i&7)))&1))&mask
  if i-a.start_offset+1>=length and word==target:
   hits.append(i-length+1)
   if len(hits)==a.subsequent+1:break
if len(hits)<a.subsequent+1:raise RuntimeError('not enough occurrences in bitstream')
gaps=[b-a for a,b in zip(hits,hits[1:])]
fields=['occurrence','bit_offset','starting_scalar','gap_from_previous','distance_from_first']
with a.csv.open('w',newline='') as f:
 w=csv.DictWriter(f,fieldnames=fields,lineterminator='\n');w.writeheader()
 for i,offset in enumerate(hits):w.writerow({'occurrence':i,'bit_offset':offset,'starting_scalar':offset+1,
   'gap_from_previous':gaps[i-1] if i else '', 'distance_from_first':offset-hits[0]})
counts=collections.Counter(gaps)
summary={'pattern':a.pattern,'start_offset':a.start_offset,'first_scalar':hits[0]+1,
 'subsequent_occurrences':a.subsequent,'last_scalar':hits[-1]+1,'gaps':len(gaps),
 'mean':statistics.mean(gaps),'population_std':statistics.pstdev(gaps),'median':statistics.median(gaps),
 'min':min(gaps),'max':max(gaps),'gcd':math.gcd(*gaps),
 'repeated_exact_gaps':{str(k):v for k,v in sorted(counts.items()) if v>1},
 'caveat':'These are 100 selected adjacent gaps within one finite walk; any post-hoc pattern scans require correction and a held-out test.'}
a.summary.write_text(json.dumps(summary,indent=2)+'\n');print(json.dumps(summary,indent=2))
