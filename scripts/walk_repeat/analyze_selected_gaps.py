#!/usr/bin/env python3
"""Summarize sorted scalar gaps from exact selected-pattern scans."""
import argparse
import collections
import gzip
import json
import math
from pathlib import Path
import statistics

N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
ap = argparse.ArgumentParser(description=__doc__)
ap.add_argument('--input', required=True, type=Path)
ap.add_argument('--pattern-id', type=int, default=0)
ap.add_argument('--output', required=True, type=Path)
a = ap.parse_args()
with gzip.open(a.input, 'rt') as f:
    data = json.load(f)
p = next(x for x in data['patterns'] if x['pattern_id']==a.pattern_id)
occ = p['occurrences']
positions = [int(x['abs_scalar_hex'],16) for x in occ]
if positions != sorted(positions) or len(set(positions)) != len(positions):
    raise ValueError('occurrences not strictly sorted by scalar')
gaps = [v-u for u,v in zip(positions,positions[1:])]
if gaps != [int(x) for x in p['gaps_ascending_decimal']]:
    raise ValueError('reported sorted gaps disagree')
if len(positions)>1 and int(p['wrap_gap_decimal']) != N-positions[-1]+positions[0]:
    raise ValueError('reported wrap gap disagrees')
within=[]; by_component=collections.defaultdict(list); between=0
for x,y,gap in zip(occ,occ[1:],gaps):
    if x['component_id']==y['component_id']:
        within.append(gap); by_component[x['component_id']].append(gap)
    else:
        between+=1
successive=[(u,v) for gs in by_component.values() for u,v in zip(gs,gs[1:])]
lag=statistics.correlation([x for x,y in successive],[y for x,y in successive]) if len(successive)>1 else None
summary={'kind':data['kind'],'pattern_bits':p['pattern_bits'],'occurrences':len(positions),
         'components':len({x['component_id'] for x in occ}), 'linear_gaps':len(gaps),
         'within_component_gaps':len(within),'between_component_gaps':between,
         'within_gap_min':min(within,default=None),'within_gap_max':max(within,default=None),
         'within_gap_mean':statistics.mean(within) if within else None,
         'within_gap_median':statistics.median(within) if within else None,
         'within_gap_gcd':math.gcd(*within) if within else None,
         'within_gap_distinct_count':len(set(within)),
         'within_gap_even_count':sum(x%2==0 for x in within),
         'within_gap_odd_count':sum(x%2==1 for x in within),
         'within_component_successive_gap_pairs':len(successive),
         'within_component_lag1_pearson':lag,'first_five_linear_gaps':gaps[:5],
         'note':'One selected pattern; gaps are conditional on the finite sampled walks. Correlation is descriptive, not a significance test.'}
a.output.write_text(json.dumps(summary,indent=2)+'\n')
print(json.dumps(summary,indent=2))
