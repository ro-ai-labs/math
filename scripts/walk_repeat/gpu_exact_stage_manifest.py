#!/usr/bin/env python3
"""Prepare an immutable manifest for a staged exact repeat search.

Deferred components may be absent or incomplete, but must be complete before
phase 2 starts. Every non-deferred input must already have its final length.
"""
import argparse,csv,hashlib,json
from pathlib import Path
ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('table',type=Path);ap.add_argument('output',type=Path)
ap.add_argument('--defer',action='append',default=[],required=True,help='component id that will be produced later; repeat as needed')
ap.add_argument('--verify-null-sha',action='store_true',help='verify completed generator metadata and its file hash')
a=ap.parse_args()
with a.table.open(newline='') as f:rows=list(csv.DictReader(f,delimiter='\t'))
ids=[r['component_id'] for r in rows];deferred=set(a.defer)
if not rows or len(set(ids))!=len(ids) or not deferred or not deferred<set(ids):raise ValueError('invalid components or deferred set')
rows=[r for r in rows if r['component_id'] not in deferred]+[r for r in rows if r['component_id'] in deferred];short_components=len(rows)-len(deferred)
shards=[];verified=[];short_shards=None
for i,r in enumerate(rows):
 p=Path(r['path']);off=int(r['bit_offset']);length=int(r['bit_length'])
 if off<0 or off%16 or length<64:raise ValueError('invalid bit range or unaligned initial offset')
 if i<short_components:
  if off+length>p.stat().st_size*8:raise ValueError(f'short or incomplete file {p}')
  if a.verify_null_sha:
   m=json.loads(p.with_suffix('.json').read_text())
   if m['mode']!='os_random' or m['stream']!=r['component_id'] or int(m['bits'])!=length or off:raise ValueError(f'bad generator metadata {p}')
   h=hashlib.sha256()
   with p.open('rb') as f:
    for block in iter(lambda:f.read(1<<24),b''):h.update(block)
   if h.hexdigest()!=m['sha256']:raise ValueError(f'bad generator checksum {p}')
   verified.append(r['component_id'])
 start=0
 while True:
  n=min(1_000_000_000,length-start);shards.append((str(p),(off+start)//8,n,i))
  if start+n==length:break
  start+=999_999_872
 if i==short_components-1:short_shards=len(shards)
if short_shards%4:raise ValueError(f'{short_shards} short shards; staged prefix must align to a four-shard batch')
a.output.mkdir(parents=True,exist_ok=True)
(a.output/'files.txt').write_text(''.join(f'{p} {off} {n} {i}\n' for p,off,n,i in shards));(a.output/'components.json').write_text(json.dumps(rows,indent=2)+'\n')
plan={'short_components':short_components,'short_shards':short_shards,'total_shards':len(shards),'total_batches':(len(shards)+3)//4,'deferred_components':[r['component_id'] for r in rows[short_components:]],'verified_null_sha256_components':verified,'condition':'Deferred components must be fully generated and independently checked before any phase queries them.'}
(a.output/'plan.json').write_text(json.dumps(plan,indent=2)+'\n');print(json.dumps(plan))
