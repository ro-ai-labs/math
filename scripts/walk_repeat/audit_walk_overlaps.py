#!/usr/bin/env python3
"""Audit scalar intervals and x-coordinate reflections of retained walks.

Each manifest component is a directed sequence of L comparison bits, hence
L+1 affine points with scalars start through start+L. Components reaching or
crossing the identity are rejected. Reflections denote x(kG)=x((-k)G); they
are not equality of EC points or scalar intervals.
"""
import argparse
import csv
import hashlib
import itertools
import json
from pathlib import Path

N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
ap = argparse.ArgumentParser(description=__doc__)
ap.add_argument('--manifest', required=True, type=Path)
ap.add_argument('--output', required=True, type=Path)
a = ap.parse_args()
with a.manifest.open(newline='') as f:
    rows = list(csv.DictReader(f, delimiter='\t'))
components=[]
for row in rows:
    start=int(row['start_scalar_hex'],16)
    bits=int(row['bit_length'])
    if bits < 1 or not 1 <= start < N or start+bits >= N:
        raise ValueError(f'Invalid range or identity crossing: {row["component_id"]}')
    components.append({'name':row['component_id'], 'start':start,'end':start+bits,'bits':bits})
if len({x['name'] for x in components}) != len(components):
    raise ValueError('duplicate component id')
point_overlaps=[]; adjacent=[]; reflections=[]
for x,y in itertools.combinations(components,2):
    low=max(x['start'],y['start']); high=min(x['end'],y['end'])
    if low<=high:
        point_overlaps.append({'components':[x['name'],y['name']], 'shared_points':high-low+1,
                               'shared_comparison_bits':max(0, high-low)})
    if x['end']+1==y['start'] or y['end']+1==x['start']:
        adjacent.append([x['name'],y['name']])
    low=max(x['start'],N-y['end']);high=min(x['end'],N-y['start'])
    if low<=high:
        reflections.append({'components':[x['name'],y['name']], 'shared_x_values':high-low+1,
                            'reverse_comparison_bits':max(0,high-low),
                            'lower_reflected_scalar_hex':f'{low:064x}', 'upper_reflected_scalar_hex':f'{high:064x}'})
result={'manifest_sha256':hashlib.sha256(a.manifest.read_bytes()).hexdigest(),
        'components':len(components),'component_pairs_examined':len(components)*(len(components)-1)//2,
        'point_overlap_pairs':point_overlaps,'adjacent_nonidentity_pairs':adjacent,
        'x_reflection_pairs':reflections,
        'note':'Reflections represent reversed x-coordinates of different points. Crossing scalar zero visits the identity, which has no affine x-coordinate.'}
a.output.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
