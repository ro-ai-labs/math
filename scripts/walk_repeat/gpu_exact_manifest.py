import argparse,csv,json,os
from pathlib import Path
ap=argparse.ArgumentParser();ap.add_argument('table');ap.add_argument('out');args=ap.parse_args()
D=Path(args.out);D.mkdir(parents=True,exist_ok=True);rows=list(csv.DictReader(open(args.table),delimiter='\t'));segments=[]
assert rows and len({r['component_id'] for r in rows})==len(rows)
for seed,r in enumerate(rows):
 path=r['path'];orig=int(r['bit_offset']);length=int(r['bit_length']);assert orig%16==0 and orig+length<=os.stat(path).st_size*8
 start=0
 while True:
  n=min(1_000_000_000,length-start);assert (orig+start)%16==0 and n>=64
  segments.append((path,(orig+start)//8,n,seed))
  if start+n==length:break
  start+=999_999_872
(D/'files.txt').write_text(''.join(f'{p} {o} {n} {s}\n' for p,o,n,s in segments));(D/'components.json').write_text(json.dumps(rows,indent=2)+'\n')
print('components',len(rows),'segments',len(segments),'batches',(len(segments)+3)//4)
