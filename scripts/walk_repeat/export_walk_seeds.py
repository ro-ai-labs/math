#!/usr/bin/env python3
"""Export named center scalars and validate each retained secp256k1 component."""
import argparse
import csv
from pathlib import Path

N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
ap = argparse.ArgumentParser(description=__doc__)
ap.add_argument('--manifest', required=True, type=Path)
ap.add_argument('--output', required=True, type=Path)
a = ap.parse_args()
with a.manifest.open(newline='') as f:
    rows = list(csv.DictReader(f, delimiter='\t'))
seen_ids = set()
with a.output.open('w', newline='') as f:
    fields = ['walk_id', 'component_id', 'center_scalar_hex', 'component_start_scalar_hex',
              'component_end_scalar_hex', 'comparison_bits', 'center_kind', 'valid_private_scalar']
    w = csv.DictWriter(f, fieldnames=fields, delimiter='\t', lineterminator='\n')
    w.writeheader()
    for r in rows:
        ident = r['component_id']
        if ident in seen_ids:
            raise ValueError(f'duplicate component: {ident}')
        seen_ids.add(ident)
        start = int(r['start_scalar_hex'], 16)
        bits = int(r['bit_length'])
        end = start + bits
        if not (1 <= start < N and bits > 0 and end < N):
            raise ValueError(f'invalid start or identity crossing: {ident}')
        center = 1 if ident in ('G-positive', 'G-negative') else (start + 500000000) % N
        if not 1 <= center < N:
            raise ValueError(f'invalid center scalar: {ident}')
        w.writerow({'walk_id': r['walk_id'], 'component_id': ident,
                    'center_scalar_hex': f'{center:064x}', 'component_start_scalar_hex': f'{start:064x}',
                    'component_end_scalar_hex': f'{end:064x}', 'comparison_bits': bits,
                    'center_kind': 'generator_G' if ident in ('G-positive','G-negative') else 'sample_anchor',
                    'valid_private_scalar': 'yes'})
print(f'Validated {len(rows)} components and wrote {a.output}')
