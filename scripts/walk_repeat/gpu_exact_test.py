#!/usr/bin/env python3
"""Exercise the CUDA matcher and compare every result to brute force.

Requires nvcc and a CUDA device. Temporary test data never touches real walks.
"""
import collections
import hashlib
import json
from pathlib import Path
import random
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
def main():
    with tempfile.TemporaryDirectory(prefix='gpu-repeat-test-') as name:
     d=Path(name)
     source=(HERE/'gpu_exact.cu').read_text()
     assert source.count('(1u<<30)-1')==1 and source.count('500000000ULL*4')==1
     source=source.replace('(1u<<30)-1','(1u<<16)-1').replace('500000000ULL*4','1048576ULL*4')
     (d/'test.cu').write_text(source)
     subprocess.run(['nvcc','-O3','-std=c++17','-o',str(d/'matcher'),str(d/'test.cu')],check=True)
     random.seed(3902);common=''.join(str(random.randrange(2)) for _ in range(110));shards=[];strings=[];components=[]
     for seed in range(9):
      bits=''.join(str(random.randrange(2)) for _ in range(1000));bits=bits[:100]+common+bits[210:300]+'0'*95+bits[395:];strings.append(bits)
      path=d/f'component{seed}.bin';path.write_bytes(int(bits,2).to_bytes(125,'big'))
      components.append(dict(path=str(path),bit_offset='0',bit_length='1000',component_id=str(seed),start_scalar_hex='1'))
      for off in (0,32):shards.append((path,off,450+seed,seed,bits[off*8:off*8+450+seed]))
     (d/'files.txt').write_text(''.join(f'{p} {o} {n} {s}\n' for p,o,n,s,x in shards))
     (d/'components.json').write_text(json.dumps(components))
     subprocess.run([str(d/'matcher'),'0','5','18',str(d/'files.txt')],check=True,cwd=d)
     expected=[]
     for b in range(5):
      begin=b*4;index=collections.defaultdict(list)
      for i in range(begin,min(begin+4,len(shards))):
       p,off,n,seed,bits=shards[i]
       for ao in range(0,n-63,8):index[bits[ao:ao+64]].append((i,ao,seed,off*8+ao))
      for j in range(begin,len(shards)):
       p,off,n,seed,bits=shards[j]
       for qo in range(n-63):
        for i,ao,aseed,apos in index[bits[qo:qo+64]]:
         if seed==aseed and off*8+qo==apos:continue
         expected.append((i,ao,j,qo))
     actual=[]
     for b in range(5):
      for line in (d/f'batch{b}.tsv').read_text().splitlines()[1:]:actual.append(tuple(map(int,line.split())))
     assert len(expected)==len(set(expected)) and len(actual)==len(set(actual)) and set(actual)==set(expected)
     # The same corpus can be processed in three phases when new query shards
     # arrive later. The union must equal the uninterrupted candidate set.
     for phase in ('phase1','phase2','phase3'):(d/phase).mkdir()
     for phase,first,last,limit,start in (('phase1',0,3,12,0),('phase2',0,3,18,12),('phase3',3,5,18,0)):
      run=subprocess.run([str(d/'matcher'),str(first),str(last),str(limit),str(d/'files.txt'),str(start)],check=True,cwd=d/phase,text=True,capture_output=True)
      sha=hashlib.sha256((d/'files.txt').read_bytes()).hexdigest()
      (d/phase/'matcher.log').write_text(run.stderr)
      (d/phase/'manifest.sha256').write_text(sha+'  '+str(d/'files.txt')+'\n')
      (d/phase/'run.json').write_text(json.dumps(dict(first_batch=first,end_batch_exclusive=last,query_start=start,query_end_exclusive=limit,manifest_sha256=sha,successful_completion=True)))
     def batch(path):return [tuple(map(int,line.split())) for line in path.read_text().splitlines()[1:]]
     for b in range(5):
      combined=batch(d/'phase1'/f'batch{b}.tsv')+batch(d/'phase2'/f'batch{b}.tsv') if b<3 else batch(d/'phase3'/f'batch{b}.tsv')
      full=batch(d/f'batch{b}.tsv')
      assert len(combined)==len(set(combined))==len(full) and set(combined)==set(full)
     subprocess.run([sys.executable,str(HERE/'gpu_exact_merge_phases.py'),'--manifest',str(d/'files.txt'),'--short-shards','12','--phase1',str(d/'phase1'),'--phase2',str(d/'phase2'),'--phase3',str(d/'phase3'),'--output',str(d/'merged')],check=True,capture_output=True)
     for b in range(5):assert set(batch(d/'merged'/f'batch{b}.tsv'))==set(batch(d/f'batch{b}.tsv'))
     same=[r for r in actual if shards[r[0]][3]==shards[r[2]][3]]
     assert same and any(r[0]==r[2] for r in same) and any(shards[r[0]][3]!=shards[r[2]][3] for r in actual)
     result=subprocess.run([sys.executable,str(HERE/'gpu_exact_aggregate.py'),'--manifest',str(d/'files.txt'),'--components',str(d/'components.json'),*[str(d/f'batch{i}.tsv') for i in range(5)]],text=True,capture_output=True,check=True)
     result=json.loads(result.stdout);found=set()
     for group in result['groups']:
      for p in group['pairs']:found.add((p['length'],*sorted(((int(p['left']['component']),p['left']['offset']),(int(p['right']['component']),p['right']['offset'])))))
     bykey=collections.defaultdict(list)
     for i,s in enumerate(strings):
      for x in range(0,256+450+i-70):bykey[s[x:x+71]].append((i,x))
     maximal=set()
     for positions in bykey.values():
      for k,(a,x) in enumerate(positions):
       for b,y in positions[k+1:]:
        p=x;q=y
        while p and q and strings[a][p-1]==strings[b][q-1]:p-=1;q-=1
        n=x-p+71
        while p+n<1000 and q+n<1000 and strings[a][p+n]==strings[b][q+n]:n+=1
        maximal.add((n,*sorted(((a,p),(b,q)))))
     assert found==maximal,(len(found),len(maximal),len(found-maximal),len(maximal-found))
     print(f'PASS: {len(actual)} exact candidate pairs; {len(same)} same-component; {len(maximal)} canonical maximal pairs ≥71 bits')

if __name__ == '__main__':
    main()
