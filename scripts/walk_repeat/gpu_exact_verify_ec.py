#!/usr/bin/env python3
"""Independently verify reported real comparison patterns with secp256k1."""
import argparse
import json
from cryptography.hazmat.primitives.asymmetric import ec
N=0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
ap=argparse.ArgumentParser();ap.add_argument('results');ap.add_argument('--top',type=int,default=3);args=ap.parse_args()
rows=json.load(open(args.results))['top_200_nonoverlap'][:args.top]
if len(rows)<args.top:raise ValueError('not enough reported pairs')
for row in rows:
 for side in ('left','right'):
  m=int(row[side]['first_step_start_scalar_hex'],16);ks=[(m+i)%N for i in range(len(row['pattern'])+1)]
  if 0 in ks:raise ValueError('pattern crosses the group identity')
  xs=[ec.derive_private_key(k,ec.SECP256K1()).public_key().public_numbers().x for k in ks]
  bits=''.join('1' if b>a else '0' for a,b in zip(xs,xs[1:]))
  if bits!=row['pattern']:raise ValueError(f'point-derived pattern mismatch for {row[side]}')
print(f'PASS: independently verified {len(rows)} pairs using secp256k1 points')
