#!/usr/bin/env python3
"""Generate one independent OS-random comparison walk per input component."""
import argparse
import concurrent.futures
import csv
import json
from pathlib import Path
import subprocess

ap = argparse.ArgumentParser(description=__doc__)
ap.add_argument('--manifest', required=True, type=Path)
ap.add_argument('--output-dir', required=True, type=Path)
ap.add_argument('--output-manifest', required=True, type=Path)
ap.add_argument('--generator', required=True, type=Path)
ap.add_argument('--workers', type=int, default=4)
a = ap.parse_args()
if a.workers < 1:
    ap.error('--workers must be positive')
with a.manifest.open(newline='') as f:
    reader = csv.DictReader(f, delimiter='\t')
    fields = reader.fieldnames
    rows = list(reader)
if not rows or len({r['component_id'] for r in rows}) != len(rows):
    raise ValueError('empty manifest or duplicate components')
a.output_dir.mkdir(parents=True, exist_ok=True)

def generate(row):
    component = row['component_id']
    if not component or any(c not in 'abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789-_.' for c in component):
        raise ValueError(f'unsafe component id {component!r}')
    path = (a.output_dir / (component + '.bin')).resolve()
    metadata_path = a.output_dir / (component + '.json')
    if path.exists() or metadata_path.exists():
        raise FileExistsError(f'null output already exists: {path}')
    result = subprocess.run([str(a.generator), '--bits', row['bit_length'], '--stream', component,
                             '--output', str(path)], capture_output=True, text=True, check=True)
    metadata = json.loads(result.stdout)
    if metadata['mode'] != 'os_random' or metadata['bits'] != int(row['bit_length']):
        raise ValueError('generator metadata mismatch')
    metadata_path.write_text(json.dumps(metadata, indent=2)+'\n')
    return {**row, 'path': str(path), 'bit_offset': '0'}

with concurrent.futures.ThreadPoolExecutor(max_workers=a.workers) as executor:
    futures = {executor.submit(generate, row): row['component_id'] for row in rows}
    mapped = {}
    for future in concurrent.futures.as_completed(futures):
        component = futures[future]
        mapped[component] = future.result()
        print(json.dumps({'completed': component, 'total_completed': len(mapped), 'total': len(rows)}), flush=True)
with a.output_manifest.open('x', newline='') as f:
    writer = csv.DictWriter(f, fieldnames=fields, delimiter='\t')
    writer.writeheader()
    writer.writerows(mapped[r['component_id']] for r in rows)
