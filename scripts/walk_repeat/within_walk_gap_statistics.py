#!/usr/bin/env python3
"""Summarize consecutive occurrence distances inside each continuous walk."""
import argparse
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
ap.add_argument('--output-csv',required=True,type=Path)
ap.add_argument('--output-json',required=True,type=Path)
ap.add_argument('--pattern-id',type=int,default=0)
a=ap.parse_args()
with gzip.open(a.input,'rt') as f: data=json.load(f)
p=next(x for x in data['patterns'] if x['pattern_id']==a.pattern_id)
with a.manifest.open(newline='') as f: manifest=list(csv.DictReader(f,delimiter='\t'))
spec={r['component_id']:r for r in manifest}
if len(spec)!=len(manifest):raise ValueError('duplicate component')
group=collections.defaultdict(list)
for o in p['occurrences']:
 component=o['component_id']; row=spec[component]; k=int(o['abs_scalar_hex'],16); offset=int(o['bit_offset']); start=int(row['start_scalar_hex'],16); bits=int(row['bit_length'])
 if (start+offset)%N!=k or offset<0 or offset+len(p['pattern_bits'])>bits:raise ValueError('invalid occurrence')
 group[component].append(k)
all_gaps=[]; results=[]
for component,row in spec.items():
 coords=sorted(group.get(component, []))
 if len(coords)!=len(set(coords)):raise ValueError('duplicate occurrence')
 gaps=[b-a for a,b in zip(coords,coords[1:])]
 all_gaps.extend(gaps)
 results.append({'walk_id':row['walk_id'],'component_id':component,'walk_length_bits':int(row['bit_length']),
  'occurrences':len(coords),'gap_count':len(gaps), 'mean_gap':statistics.mean(gaps) if gaps else None,
  'population_std_gap':statistics.pstdev(gaps) if gaps else None,
  'sample_std_gap':statistics.stdev(gaps) if len(gaps)>1 else None,
  'median_gap':statistics.median(gaps) if gaps else None, 'minimum_gap':min(gaps) if gaps else None,'maximum_gap':max(gaps) if gaps else None})
if len(all_gaps)!=sum(max(0,len(v)-1) for v in group.values()):raise AssertionError('gap count mismatch')
with a.output_csv.open('w',newline='') as f:
 w=csv.DictWriter(f,fieldnames=results[0].keys());w.writeheader();w.writerows(results)
summary={'dataset':data['kind'],'pattern_bits':p['pattern_bits'],'components':len(spec),'components_with_occurrences':len(group),
 'occurrences':len(p['occurrences']),'within_component_gap_count':len(all_gaps),'mean_gap':statistics.mean(all_gaps) if all_gaps else None,
 'population_std_gap':statistics.pstdev(all_gaps) if all_gaps else None,'sample_std_gap':statistics.stdev(all_gaps) if len(all_gaps)>1 else None,
 'median_gap':statistics.median(all_gaps) if all_gaps else None,'minimum_gap':min(all_gaps) if all_gaps else None,
 'maximum_gap':max(all_gaps) if all_gaps else None,'per_component_csv':str(a.output_csv),
 'scope':'Consecutive occurrences of this selected pattern within each retained continuous component; no cross-component gaps or cyclic wrap.'}
a.output_json.write_text(json.dumps(summary,indent=2)+'\n')
print(json.dumps(summary,indent=2))
