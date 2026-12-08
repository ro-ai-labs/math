#!/usr/bin/env python3
"""Empirical distances to a selected pattern in retained finite walks.

Results describe pattern START positions, not the extra bit_length steps needed
to inspect the pattern. Random starting positions are pooled uniformly across
component candidate starts for which a full T-start lookahead is observable.
"""
import argparse
import bisect
import collections
import csv
import gzip
import json
from pathlib import Path
import statistics

N=0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
ap=argparse.ArgumentParser(description=__doc__)
ap.add_argument('--input',required=True,type=Path)
ap.add_argument('--manifest',required=True,type=Path)
ap.add_argument('--pattern-id',type=int,default=0)
ap.add_argument('--output',required=True,type=Path)
a=ap.parse_args()
with gzip.open(a.input,'rt') as f:data=json.load(f)
p=next(x for x in data['patterns'] if x['pattern_id']==a.pattern_id)
L=len(p['pattern_bits'])
with a.manifest.open(newline='') as f: spec=list(csv.DictReader(f,delimiter='\t'))
groups=collections.defaultdict(list)
for o in p['occurrences']:
 name=o['component_id']; offset=int(o['bit_offset']); groups[name].append(offset)
components=[]; gaps=[]
for row in spec:
 name=row['component_id']; bits=int(row['bit_length']); count=max(0,bits-L+1)
 pos=sorted(groups[name]);start=int(row['start_scalar_hex'],16)
 if len(pos)!=len(set(pos)) or any(x<0 or x>=count for x in pos):raise ValueError('invalid occurrence offsets')
 components.append((name,count,pos));gaps.extend(y-x for x,y in zip(pos,pos[1:]))
if not gaps:raise ValueError('no complete gaps')
gaps.sort()
mean=statistics.mean(gaps);sd=statistics.pstdev(gaps)
thresholds=sorted({0,round(mean),round(mean+sd),round(mean+2*sd)})
def gap_cdf(t):return bisect.bisect_right(gaps,t)
def coverage(t, horizon=None):
 # With a fixed horizon, every T uses the same fully observable start set.
 # Each observed match at p covers eligible x in [p-T,p], inclusive.
 if horizon is not None and (t<0 or t>horizon):raise ValueError('invalid fixed horizon')
 covered=eligible=0
 for name,count,pos in components:
  m=max(0,count-(t if horizon is None else horizon));eligible+=m
  if not m:continue
  previous_end=-1
  for v in pos:
   lo=max(0,v-t,previous_end+1);hi=min(m-1,v)
   if hi>=lo:covered+=hi-lo+1;previous_end=hi
 return covered,eligible
horizon=200000000
flo,fhi=0,horizon
while flo<fhi:
 mid=(flo+fhi)//2;hit,tot=coverage(mid,horizon)
 if tot and 10*hit>=9*tot:fhi=mid
 else:flo=mid+1
fixed_hit,fixed_total=coverage(flo,horizon)
fixed_prev=coverage(flo-1,horizon) if flo else (0,0)
fixed_2sd=coverage(round(mean+2*sd),horizon)
out={'dataset':data['kind'],'pattern_bits':p['pattern_bits'],'complete_gaps':len(gaps),
 'mean':mean,'population_std':sd,'thresholds':[{'steps':t,'complete_gap_count_at_most':gap_cdf(t),
 'complete_gap_fraction':gap_cdf(t)/len(gaps), 'random_start_covered':coverage(t)[0],
 'random_start_eligible':coverage(t)[1], 'random_start_fraction':coverage(t)[0]/coverage(t)[1]} for t in thresholds],
 'complete_gap_empirical_90th_percentile':gaps[(9*len(gaps)+9)//10-1],
 'fixed_200m_lookahead':{'horizon':horizon,'threshold_90pct_steps':flo,'covered':fixed_hit,'eligible':fixed_total,
 'previous_steps_covered':fixed_prev[0], 'previous_steps_eligible':fixed_prev[1],
 'coverage_at_mean_plus_2sd':{'steps':round(mean+2*sd),'covered':fixed_2sd[0],'eligible':fixed_2sd[1],'fraction':fixed_2sd[0]/fixed_2sd[1]}},
 'caveat':'Random-start coverage pools eligible positions with full lookahead in these observed finite components. It can change non-monotonically as eligibility changes. Selection and one null limit inference about other targets.'}
a.output.write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out,indent=2))
