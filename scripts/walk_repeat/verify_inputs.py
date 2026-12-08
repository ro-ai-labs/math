#!/usr/bin/env python3
"""Verify packed component lengths and SHA-256 digests against retained manifests."""
import argparse
import csv
import hashlib
import json
from pathlib import Path

ap = argparse.ArgumentParser(description=__doc__)
ap.add_argument('manifest', type=Path)
ap.add_argument('hashes', type=Path)
a = ap.parse_args()
metadata = json.loads(a.hashes.read_text())
items = metadata.get('streams', metadata.get('components'))
if not isinstance(items, list):
    raise ValueError('unsupported hash metadata')
expected = {x['component_id']: x for x in items}
if len(expected) != len(items):
    raise ValueError('duplicate component in hash metadata')
with a.manifest.open(newline='') as f:
    rows = list(csv.DictReader(f, delimiter='\t'))
if len(rows) != len(expected) or len({r['component_id'] for r in rows}) != len(rows):
    raise ValueError('manifest components differ from hash metadata')
for i, row in enumerate(rows, 1):
    component = row['component_id']
    e = expected[component]
    bits = int(row['bit_length'])
    if bits != int(e.get('bit_length', e.get('bits'))):
        raise ValueError(f'bit length mismatch: {component}')
    path = Path(row['path'])
    if path.stat().st_size != (bits + 7)//8 or int(row['bit_offset']) != 0:
        raise ValueError(f'file size or physical offset mismatch: {component}')
    h = hashlib.sha256()
    with path.open('rb') as src:
        for chunk in iter(lambda: src.read(4 << 20), b''):
            h.update(chunk)
    if h.hexdigest() != e['sha256']:
        raise ValueError(f'SHA-256 mismatch: {component}')
print(f'OK: {len(rows)} components; all bit lengths, file sizes and SHA-256 digests match')
