#!/usr/bin/env python3
import csv
import random
import subprocess
import tempfile
from pathlib import Path

HERE=Path(__file__).resolve().parent

def packed(bits):
    bits += '0'*(-len(bits)%8)
    return bytes(int(bits[i:i+8],2) for i in range(0,len(bits),8))

def check(exe, words, walks, root, name):
    dictionary=root/f'{name}-dictionary.tsv'
    dictionary.write_text(''.join(f'{i}\t{s}\n' for i,s in enumerate(words)))
    manifest=root/f'{name}-walks.tsv'
    with manifest.open('w',newline='') as f:
        w=csv.writer(f,delimiter='\t',lineterminator='\n')
        w.writerow(['walk_id','component_id','path','bit_offset','bit_length','start_scalar_hex'])
        for i,s in enumerate(walks):
            path=root/f'{name}-w{i}.bin';path.write_bytes(packed(s));w.writerow([i,f'walk{i}',path,0,len(s),'1'])
    output=root/f'{name}-out.tsv'
    subprocess.run([exe,str(dictionary),str(manifest),str(output)],check=True,stdout=subprocess.DEVNULL)
    with output.open() as f:
        actual=[(int(x['pattern_id']),x['component_id'],int(x['bit_offset'])) for x in csv.DictReader(f,delimiter='\t')]
    expected=[(i,f'walk{j}',k) for i,p in enumerate(words) for j,s in enumerate(walks)
              for k in range(len(s)-len(p)+1) if s[k:k+len(p)]==p]
    assert len(set(actual))==len(actual),'duplicate records'
    assert set(actual)==set(expected),(len(actual),len(expected),set(expected)-set(actual),set(actual)-set(expected))
    print(name,'passed',len(actual),'matches')

with tempfile.TemporaryDirectory() as d:
    root=Path(d);exe=root/'scan'
    subprocess.run(['/usr/local/cuda-12.6/bin/nvcc','-O2','-std=c++17','-DSCAN_CHUNK_BYTES=64',str(HERE/'scan_selected_patterns.cu'),'-o',str(exe)],check=True)
    rng=random.Random(44);random_bits=lambda n:''.join(rng.choice('01') for _ in range(n))
    prefix='0'*64
    for n in (32,48,70):
        planted=[random_bits(n) for _ in range(16)]
        if n==70: planted += [prefix, prefix+'101010', prefix+'111111']
        else: planted += ['0'*n,'1'*n]
        # Includes unaligned positions, distinct components, exact tail and chunk-crossing matches.
        walks=[random_bits(i)+p+random_bits(300)+p+random_bits(17) for i,p in enumerate(planted)]
        walks += ['01'*500+'0'*100,'1'*17+planted[0], '0'*997+planted[-1]]
        check(str(exe),planted,walks,root,str(n))
