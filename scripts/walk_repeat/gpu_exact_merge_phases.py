#!/usr/bin/env python3
"""Merge staged exact GPU searches without repeating early–early queries."""
import argparse,csv,hashlib,json,re
from pathlib import Path
ap=argparse.ArgumentParser();ap.add_argument('--manifest',type=Path,required=True);ap.add_argument('--short-shards',type=int,required=True)
for name in ('phase1','phase2','phase3','output'):ap.add_argument('--'+name,type=Path,required=True)
a=ap.parse_args();rows=[x.split() for x in a.manifest.read_text().splitlines()];total=len(rows);short=a.short_shards
if not (0<short<total and short%4==0):raise ValueError('short shard count must be positive, below total, and divisible by four')
sb=short//4;tb=(total+3)//4;digest=hashlib.sha256(a.manifest.read_bytes()).hexdigest()
plans=[(a.phase1,0,sb,0,short),(a.phase2,0,sb,short,total),(a.phase3,sb,tb,0,total)]
for d,first,end,qstart,qend in plans:
 info=json.loads((d/'run.json').read_text());want={'first_batch':first,'end_batch_exclusive':end,'query_start':qstart,'query_end_exclusive':qend,'manifest_sha256':digest,'successful_completion':True}
 for k,v in want.items():
  if info.get(k)!=v:raise ValueError(f'{d}: invalid {k}: {info.get(k)!r}, expected {v!r}')
 seen=[int(x) for x in re.findall(r'^batch (\d+) anchors \d+ seconds ',(d/'matcher.log').read_text(),flags=re.M)]
 if seen!=list(range(first,end)):raise ValueError(f'{d}: incomplete or duplicate batch log')
 if (d/'manifest.sha256').read_text().split()[0]!=digest:raise ValueError(f'{d}: manifest hash mismatch')
if a.output.exists() and any(a.output.iterdir()):raise ValueError('output directory must be empty')
a.output.mkdir(parents=True,exist_ok=True);records=0
for batch in range(tb):
 phase_inputs=[(a.phase1,0,short),(a.phase2,short,total)] if batch<sb else [(a.phase3,0,total)]
 dest=a.output/f'batch{batch}.tsv';tmp=dest.with_suffix('.tmp')
 with tmp.open('w') as out:
  out.write('anchor_file\tanchor_offset\tquery_file\tquery_offset\n')
  for directory,qstart,qend in phase_inputs:
   with (directory/f'batch{batch}.tsv').open() as f:
    if f.readline().strip()!='anchor_file\tanchor_offset\tquery_file\tquery_offset':raise ValueError('bad header')
    for line in f:
     ai,ao,qi,qo=map(int,line.split())
     if not (batch*4<=ai<min(batch*4+4,total) and max(batch*4,qstart)<=qi<qend):raise ValueError('candidate outside phase schedule')
     out.write(line);records+=1
 tmp.replace(dest)
certificate={'manifest_sha256':digest,'short_shards':short,'total_shards':total,'total_batches':tb,'records':records,
 'phase_directories':[str(p[0]) for p in plans], 'coverage':'short-short, short-long and long-long triangular query sets partition the full schedule',
 'condition':'Correctness assumes full invocations and unchanged source streams; batch logs and rows alone cannot prove those conditions.'}
(a.output/'merge_certificate.json').write_text(json.dumps(certificate,indent=2)+'\n')
print(json.dumps(certificate))
