#!/usr/bin/env python3
"""Stream pairwise maximal-repeat JSONL and keep the longest disjoint/overlap pairs."""
import argparse
import heapq
import json
from pathlib import Path

ap = argparse.ArgumentParser(description=__doc__)
ap.add_argument('input', type=Path)
ap.add_argument('--top', type=int, default=200)
ap.add_argument('--min-length', type=int, required=True, help='exhaustive input threshold')
ap.add_argument('--output', type=Path, required=True)
a = ap.parse_args()
if a.top <= 0 or a.min_length <= 0:
    ap.error('--top and --min-length must be positive')
heaps = {False: [], True: []}
counts = {False: 0, True: 0}
with a.input.open() as f:
    for serial, line in enumerate(f):
        if not line.strip():
            continue
        row = json.loads(line)
        if int(row['length_bits']) < a.min_length:
            raise ValueError('input contains a match below --min-length')
        overlap = bool(row['overlap'])
        counts[overlap] += 1
        item = (int(row['length_bits']), serial, row)
        heap = heaps[overlap]
        if len(heap) < a.top:
            heapq.heappush(heap, item)
        elif item[:2] > heap[0][:2]:
            heapq.heapreplace(heap, item)
result = {'source': str(a.input), 'exhaustive_min_length': a.min_length,
          'top_disjoint_certified_if_input_complete': counts[False] >= a.top,
          'top_overlapping_certified_if_input_complete': counts[True] >= a.top, 'counts': {'disjoint': counts[False], 'overlapping': counts[True]},
          'top_disjoint': [x[2] for x in sorted(heaps[False], reverse=True)],
          'top_overlapping': [x[2] for x in sorted(heaps[True], reverse=True)]}
a.output.write_text(json.dumps(result, indent=2)+'\n')
