#!/usr/bin/env python3
"""Resume fixed-G comparison generation in independent OpenSSL-verified chunks."""
import argparse, concurrent.futures, hashlib, json, os, pathlib, shutil, subprocess, time

def main():
 p=argparse.ArgumentParser();p.add_argument('--exe',default='/tmp/reference_walk');p.add_argument('--directory',default='/tmp/g-reference-10b');p.add_argument('--bits',type=int,default=10_000_000_000);p.add_argument('--chunk',type=int,default=10_000_000);p.add_argument('--workers',type=int,default=16);a=p.parse_args()
 if a.bits<8 or a.bits%8 or a.chunk<8 or a.chunk%8 or a.workers<1: p.error('bits and chunk must be positive multiples of eight')
 root=pathlib.Path(a.directory);blocks=root/'blocks';blocks.mkdir(parents=True,exist_ok=True)
 config={'start_scalar':1,'bits':a.bits,'chunk_bits':a.chunk,'bit_order':'MSB-first','rule':'bit[i] = 1 iff x((1+i)G) > x(G)'}
 meta=root/'metadata.json'
 if meta.exists() and json.loads(meta.read_text())!=config: raise RuntimeError('existing metadata mismatch')
 meta.write_text(json.dumps(config,indent=2)+'\n')
 sizes=[min(a.chunk,a.bits-i) for i in range(0,a.bits,a.chunk)]
 def run(i):
  path=blocks/f'{i:06d}.bin';size=sizes[i]
  if path.exists():
   if path.stat().st_size!=size//8: raise RuntimeError(f'wrong block size {path}')
   return i
  tmp=blocks/f'{i:06d}.partial'
  subprocess.run([a.exe,str(1+i*a.chunk),str(size),str(tmp)],check=True)
  if tmp.stat().st_size!=size//8: raise RuntimeError(f'wrong block size {tmp}')
  os.replace(tmp,path);return i
 start=time.monotonic()
 with concurrent.futures.ThreadPoolExecutor(max_workers=a.workers) as pool:
  for done,i in enumerate(pool.map(run,range(len(sizes))),1):
   if done%10==0 or done==len(sizes):print(f'{done}/{len(sizes)} chunks ({time.monotonic()-start:.1f} s)',flush=True)
 result=root/'g-reference.bits';tmp=root/'g-reference.partial';h=hashlib.sha256()
 with tmp.open('wb') as out:
  for i in range(len(sizes)):
   with (blocks/f'{i:06d}.bin').open('rb') as src:
    while True:
     data=src.read(1024*1024)
     if not data:break
     out.write(data);h.update(data)
 os.replace(tmp,result)
 print(json.dumps({'bits':a.bits,'path':str(result),'sha256':h.hexdigest(),'elapsed_seconds':round(time.monotonic()-start,1)}),flush=True)
if __name__=='__main__':main()
