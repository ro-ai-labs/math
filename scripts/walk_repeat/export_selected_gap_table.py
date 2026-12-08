#!/usr/bin/env python3
"""Export exact scalar-sorted gaps from a selected-pattern scan as TSV."""
import argparse
import csv
import gzip
import json
from pathlib import Path

N=0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
ap=argparse.ArgumentParser(description=__doc__)
ap.add_argument('--input',required=True,type=Path)
ap.add_argument('--pattern-id',type=int,default=0)
ap.add_argument('--output',required=True,type=Path)
a=ap.parse_args()
with gzip.open(a.input,'rt') as f: data=json.load(f)
p=next(x for x in data['patterns'] if x['pattern_id']==a.pattern_id)
o=p['occurrences']; values=[int(x['abs_scalar_hex'],16) for x in o]
if values!=sorted(set(values)):raise ValueError('occurrences must be distinct and sorted')
gaps=[b-a for a,b in zip(values,values[1:])]
if gaps!=[int(x) for x in p['gaps_ascending_decimal']]:raise ValueError('inconsistent gaps')
fields=['pattern_bits','from_component','from_scalar_hex','to_component','to_scalar_hex','gap_decimal','gap_hex','relation','gap_kind']
with a.output.open('w',newline='') as f:
 w=csv.DictWriter(f,fieldnames=fields,delimiter='\t',lineterminator='\n');w.writeheader()
 def emit(x,y,g,kind):
  w.writerow({'pattern_bits':p['pattern_bits'],'from_component':x['component_id'],'from_scalar_hex':x['abs_scalar_hex'],
              'to_component':y['component_id'],'to_scalar_hex':y['abs_scalar_hex'],'gap_decimal':g,'gap_hex':f'{g:064x}',
              'relation':'within_component' if x['component_id']==y['component_id'] else 'between_components','gap_kind':kind})
 for x,y,g in zip(o,o[1:],gaps):emit(x,y,g,'ascending')
 if len(o)>1:
  wrap=(values[0]-values[-1])%N
  if wrap!=int(p['wrap_gap_decimal']):raise ValueError('inconsistent wrap')
  emit(o[-1],o[0],wrap,'wrap')
print(f'Wrote {len(gaps)} ascending gaps and {int(len(o)>1)} wrap gap to {a.output}')
