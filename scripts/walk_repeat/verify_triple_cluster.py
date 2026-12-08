#!/usr/bin/env python3
"""Reproduce one post-hoc 70-bit triple found through the >=71-bit search.

This confirms the three reported occurrences and pairwise maximal matches; it
is not an exhaustive 70-bit or triple search. Reads retained packed comparison
streams and independently regenerates affine points with OpenSSL.
"""
import argparse
import csv
import gzip
import json
import mmap
from contextlib import ExitStack
from pathlib import Path
from cryptography.hazmat.primitives.asymmetric import ec

N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
ROOT = Path(__file__).resolve().parent
SHARED = '1010110101010101010101001010100110101101001101011010010101010101010101'
OFFSETS = {'seed-33': 472229726, 'seed-86': 1481654960, 'seed-121': 21772888611}
SOURCE = [({('seed-33', 472229724), ('seed-121', 21772888609)}, 72),
          ({('seed-86', 1481654960), ('seed-121', 21772888611)}, 74)]


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--manifest', type=Path, default=ROOT/'local_data/real.tsv')
    p.add_argument('--pair-records', type=Path, default=ROOT/'results/comparison_standard_pairs_ge71.jsonl.gz')
    p.add_argument('--output', type=Path)
    a = p.parse_args()
    with a.manifest.open(newline='') as f:
        rows = {r['component_id']: r for r in csv.DictReader(f, delimiter='\t')}
    sources = []
    with gzip.open(a.pair_records, 'rt') as f:
        for line in f:
            record = json.loads(line)
            ids = {(record[x]['component_id'], record[x]['bit_offset']) for x in ('left','right')}
            if any(ids == target and record['length_bits'] == length for target,length in SOURCE):
                sources.append(record)
    if len(sources) != 2:
        raise ValueError('the two discovery source records were not found exactly once')
    result = {'status':'post-hoc verified example',
              'ascertainment':'Found via two >=71-bit maximal pairs. No exhaustive 70-bit or triple census was performed; one null sample provides no calibrated significance.',
              'shared_pattern':SHARED, 'source_records':sources, 'occurrences':[], 'pairwise_maximal':[],
              'same_or_standard_glv_relations':[]}
    with ExitStack() as stack:
        streams = {}
        for name, pos in OFFSETS.items():
            row=rows[name]
            src=stack.enter_context(open(row['path'],'rb'))
            data=stack.enter_context(mmap.mmap(src.fileno(),0,access=mmap.ACCESS_READ))
            start=int(row['bit_offset']); length=int(row['bit_length'])
            if not (pos>0 and pos+len(SHARED)<length):
                raise ValueError('selected occurrence or boundary outside component')
            def bit(i, data=data, start=start):
                j=start+i
                return (data[j//8]>>(7-j%8))&1
            observed=''.join(str(bit(pos+i)) for i in range(len(SHARED)))
            scalar=(int(row['start_scalar_hex'],16)+pos)%N
            if observed != SHARED or scalar == 0 or scalar+len(SHARED)>=N:
                raise ValueError('data mismatch or ECC identity in verification range')
            xs=[ec.derive_private_key(scalar+i,ec.SECP256K1()).public_key().public_numbers().x
                for i in range(len(SHARED)+1)]
            direct=''.join(str(int(x1>x0)) for x0,x1 in zip(xs,xs[1:]))
            if direct!=observed:
                raise AssertionError('fresh OpenSSL points do not reproduce the pattern')
            streams[name]=(pos,length,bit,scalar)
            result['occurrences'].append({'component_id':name,'bit_offset':pos,
                'start_scalar_hex':row['start_scalar_hex'],'abs_scalar_hex':f'{scalar:064x}',
                'preceding_bit':bit(pos-1),'following_bit':bit(pos+len(SHARED)),
                'fresh_openssl_points_verified':len(SHARED)+1})
        names=list(OFFSETS)
        for i,name in enumerate(names):
            for other in names[i+1:]:
                p0,l0,b0,k0=streams[name]; p1,l1,b1,k1=streams[other]
                left=0
                while p0-left>0 and p1-left>0 and b0(p0-left-1)==b1(p1-left-1):left+=1
                right=0
                while p0+right<l0 and p1+right<l1 and b0(p0+right)==b1(p1+right):right+=1
                if p0-left<=0 or p1-left<=0 or p0+right>=l0 or p1+right>=l1:
                    raise AssertionError('pairwise match unexpectedly hits a component boundary')
                result['pairwise_maximal'].append({'left_component':name,'left_offset':p0-left,
                    'right_component':other,'right_offset':p1-left,'length_bits':left+right,
                    'left_boundary_differs':b0(p0-left-1)!=b1(p1-left-1),
                    'right_boundary_differs':b0(p0+right)!=b1(p1+right)})
                omega=pow(2,(N-1)//3,N)
                if omega==1 or (omega*omega+omega+1)%N:raise AssertionError('bad cube root')
                relatives={sign*pow(omega,power,N)*k0%N for sign in (-1,1) for power in range(3)}
                result['same_or_standard_glv_relations'].append({'components':[name,other],
                    'related_by_plus_minus_and_cube_root':k1 in relatives})
    expected={('seed-33','seed-86'):70,('seed-33','seed-121'):72,('seed-86','seed-121'):74}
    for r in result['pairwise_maximal']:
        if r['length_bits'] != expected[(r['left_component'],r['right_component'])]:
            raise AssertionError('pairwise maximal length changed')
    output=json.dumps(result,indent=2)+'\n'
    if a.output:a.output.write_text(output)
    else:print(output,end='')

if __name__=='__main__':main()
