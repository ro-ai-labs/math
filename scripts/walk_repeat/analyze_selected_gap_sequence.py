#!/usr/bin/env python3
"""Summarize scalar-sorted within-component gap sequences of selected patterns."""
import argparse
import collections
import gzip
import json
import math
import statistics
from pathlib import Path

ap=argparse.ArgumentParser(description=__doc__)
ap.add_argument('summary',type=Path)
ap.add_argument('--pattern-id',type=int,default=0)
ap.add_argument('--output',type=Path,required=True)
a=ap.parse_args()
with gzip.open(a.summary,'rt') as f: r=json.load(f)
p=next(x for x in r['patterns'] if x['pattern_id']==a.pattern_id)
groups=collections.defaultdict(list)
for v in p['occurrences']:groups[v['component_id']].append(int(v['abs_scalar_hex'],16))
sequences=[[y-x for x,y in zip(xs,xs[1:])] for xs in map(sorted,groups.values())]
allgaps=[x for seq in sequences for x in seq]
hist=collections.Counter(allgaps)
correlation={}
try:
 import numpy as np
 for lag in (1,2,3,5,10):
  pairs=[(s[:-lag],s[lag:]) for s in sequences if len(s)>lag]
  if not pairs:correlation[str(lag)]=None;continue
  left=np.concatenate([x for x,y in pairs]).astype(float);right=np.concatenate([y for x,y in pairs]).astype(float)
  correlation[str(lag)]={'n':len(left),'pearson':float(np.corrcoef(left,right)[0,1])}
except ImportError:
 correlation={'status':'numpy unavailable'}
result={'kind':r['kind'],'pattern_bits':p['pattern_bits'],'occurrences':len(p['occurrences']),
 'components':len(groups),'within_component_consecutive_gaps':len(allgaps),
 'distinct_within_gaps':len(hist),'gcd':math.gcd(*allgaps),'min':min(allgaps) if allgaps else None,
 'median':statistics.median(allgaps) if allgaps else None,'max':max(allgaps) if allgaps else None,
 'even':sum(x%2==0 for x in allgaps),'odd':sum(x%2 for x in allgaps),
 'counts_at_most':{str(t):sum(x<=t for x in allgaps) for t in (1000000,10000000,100000000)},
 'correlations_within_component':correlation,
 'warning':'Descriptive correlations, not calibrated tests; dictionary pattern selected from real data.'}
a.output.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
