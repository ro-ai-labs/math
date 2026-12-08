#!/usr/bin/env python3
"""Compare recurrence of G's prefixes with a matched null within one 10M-bit window.

This is a fixed exploratory sample; prefix choice comes from real G. It is not
a full dataset scan, search across all candidate strings, or significance test.
"""
import argparse
import json
from pathlib import Path
import numpy as np

ap=argparse.ArgumentParser(description=__doc__)
ap.add_argument('--real',type=Path,required=True)
ap.add_argument('--null',type=Path,required=True)
ap.add_argument('--bits',type=int,default=10_000_000)
ap.add_argument('--output',type=Path,required=True)
a=ap.parse_args()
if a.bits < 32:ap.error('need at least 32 comparison bits')
def read(path):
 with path.open('rb') as f:raw=f.read((a.bits+7)//8)
 if len(raw)*8<a.bits:raise ValueError('input shorter than requested window')
 return np.unpackbits(np.frombuffer(raw,dtype=np.uint8))[:a.bits]
real=read(a.real);null=read(a.null);prefix=real[:32]
lengths=[1,2,3,4,8,12,16,20,24,32]
def scan(bits):
 out=[]
 for length in lengths:
  value=0
  for v in prefix[:length]:value=(value<<1)|int(v)
  size=len(bits)-length+1; code=np.zeros(size,dtype=np.uint32)
  for i in range(length):
   np.left_shift(code,1,out=code);np.bitwise_or(code,bits[i:i+size],out=code)
  hits=np.flatnonzero(code==value);gaps=np.diff(hits)
  mean=float(gaps.mean()) if len(gaps) else None
  sd=float(gaps.std()) if len(gaps) else None
  out.append({'length':length,'pattern_bits':''.join(str(int(x)) for x in prefix[:length]),
              'occurrences':int(len(hits)),'complete_gaps':int(len(gaps)),
              'mean_gap':mean,'population_std':sd,'cv':sd/mean if mean else None})
 return out
out={'bits_per_dataset':a.bits,'real':scan(real),'null':scan(null),
     'caveats':['Prefixes chosen from actual G; first contiguous G-positive component only.',
                'Null coordinates are independently generated; equal labels do not imply elliptic points.',
                'Gaps require two hits inside the finite window; no cross-boundary or incomplete gaps.',
                'Exploratory; no held-out validation or probability claim.']}
a.output.write_text(json.dumps(out,indent=2)+'\n')
print('wrote',a.output)
