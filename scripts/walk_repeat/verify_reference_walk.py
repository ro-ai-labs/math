#!/usr/bin/env python3
"""Check every assembled byte against verified chunks, record SHA-256, optionally remove chunks."""
import argparse, hashlib, json, pathlib, shutil
p=argparse.ArgumentParser();p.add_argument('directory',type=pathlib.Path);p.add_argument('--remove-verified-chunks',action='store_true');a=p.parse_args()
root=a.directory;meta=json.loads((root/'metadata.json').read_text());bits=meta['bits'];chunk=meta['chunk_bits'];final=root/'g-reference.bits';blocks=root/'blocks'
if final.stat().st_size != bits//8:raise RuntimeError('assembled file size mismatch')
h=hashlib.sha256();n=0
with final.open('rb') as f:
 for idx,offset in enumerate(range(0,bits,chunk)):
  path=blocks/f'{idx:06d}.bin';want=path.read_bytes();expected=min(chunk,bits-offset)//8
  if len(want)!=expected:raise RuntimeError(f'wrong chunk size {path}')
  actual=f.read(expected)
  if actual!=want:raise RuntimeError(f'assembled bytes differ: {path}')
  h.update(actual);n+=1
 if f.read(1):raise RuntimeError('extra trailing data')
checksum=h.hexdigest()
(root/'g-reference.sha256').write_text(f'{checksum}  g-reference.bits\n')
report={'sha256':checksum,'bits':bits,'bytes':bits//8,'chunks_bytewise_compared':n,'verification':'all assembled bytes match completed chunks; generator independently checked 66 scalar multiples per chunk'}
(root/'completion.json').write_text(json.dumps(report,indent=2)+'\n')
if a.remove_verified_chunks:shutil.rmtree(blocks)
print(json.dumps(report))
