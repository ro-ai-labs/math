#!/usr/bin/env python3
"""Histogram consecutive in-component gaps in the saved selected-pattern scans.

Run: MPLCONFIGDIR=/tmp/matplotlib-ecc python3 scripts/walk_repeat/gap_histograms.py
The scans and selected patterns are inputs; this program does not rescan walks.
"""
import csv
import gzip
import json
from collections import defaultdict
from pathlib import Path

import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import numpy as np

HERE = Path(__file__).resolve().parent
DATA = HERE / 'results' / 'selected_exact'
ORDER = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
SPECS = [
    ('original', 'Selected pattern', '10110110010010101010010110110101', '32', 10_000_000, 20),
    ('G', 'At G (offset 0)', '11001001001101100010101001010010', 'g-near32', 50_000_000, 20),
    ('near_G', 'Near G (offset 12)', '01100010101001010010111010101000', 'g-near32', 50_000_000, 20),
]

def read_gaps(prefix, source, bits):
    path = DATA / (f'{source}32-summary.json.gz' if prefix == '32' else f'{prefix}-{source}-summary.json.gz')
    with gzip.open(path, 'rt') as f:
        data = json.load(f)
    selected = [p for p in data['patterns'] if p['pattern_bits'] == bits]
    if len(selected) != 1:
        raise ValueError(f'Expected exactly one {bits} in {path}')
    per_walk = defaultdict(list)
    for record in selected[0]['occurrences']:
        per_walk[record['component_id']].append((int(record['bit_offset']), int(record['abs_scalar_hex'], 16)))
    gaps = []
    for component, values in per_walk.items():
        values.sort()
        for (off1, scalar1), (off2, scalar2) in zip(values, values[1:]):
            gap = off2 - off1
            if gap <= 0 or (scalar2 - scalar1) % ORDER != gap:
                raise ValueError(f'Inconsistent scalar/offset in {component}')
            gaps.append(gap)
    return gaps, len(per_walk), path

def main():
    fig, axes = plt.subplots(1, 3, figsize=(18, 11), sharey=False, layout='constrained')
    rows = []
    meta = {}
    for ax, (ident, label, bits, prefix, width, nbin) in zip(axes, SPECS):
        bins = np.arange(nbin + 1, dtype=np.int64) * width
        results = {}
        for src in ('real', 'null'):
            gaps, components, path = read_gaps(prefix, src, bits)
            if not gaps:
                raise ValueError(f'No gaps in {path}')
            # numpy's last bin includes its right edge, so histogram only [0,limit).
            counts = np.histogram([g for g in gaps if g < bins[-1]], bins=bins)[0].tolist()
            counts.append(sum(g >= bins[-1] for g in gaps))
            if sum(counts) != len(gaps):
                raise AssertionError('Bins do not cover observed gaps')
            results[src] = {'gaps': gaps, 'counts': counts, 'percent': [100*c/len(gaps) for c in counts]}
            meta[f'{ident}_{src}'] = {'gap_count': len(gaps), 'components_with_hits': components, 'source': path.name, 'mean': float(np.mean(gaps)), 'population_std': float(np.std(gaps)), 'minimum': min(gaps), 'maximum': max(gaps)}
        y = np.arange(nbin + 1)
        ax.barh(y - .18, results['real']['percent'], height=.36, color='#245a91', label=f"secp256k1 (n={len(results['real']['gaps']):,})")
        ax.barh(y + .18, results['null']['percent'], height=.36, color='#de8c35', label=f"uniform comparison null (n={len(results['null']['gaps']):,})")
        m = width // 1_000_000
        labels = [f'{i*m}–{(i+1)*m}' for i in range(nbin)] + [f'≥{nbin*m}']
        ax.set_yticks(y, labels)
        ax.invert_yaxis()
        ax.set_title(f'{label}\n{bits}', fontsize=10)
        ax.set_xlabel('Share of observed gaps (%)')
        ax.set_ylabel('Gap in millions of scalar steps')
        ax.grid(axis='x', alpha=.2)
        ax.set_axisbelow(True)
        ax.legend(fontsize=8, loc='lower right')
        for i in range(nbin + 1):
            rows.append({'pattern': ident, 'pattern_bits': bits, 'lower_steps': int(i*width), 'upper_steps_exclusive': int((i+1)*width) if i < nbin else '', 'secp_count': results['real']['counts'][i], 'secp_percent': results['real']['percent'][i], 'null_count': results['null']['counts'][i], 'null_percent': results['null']['percent'][i]})
    fig.suptitle('Gaps between consecutive occurrences within the same continuous walk', fontsize=15)
    fig.text(.5, -.005, 'Last bin is overflow. Finite walk boundaries censor incomplete gaps; the null is one matched random dataset.', ha='center', fontsize=10)
    for ext in ('png', 'svg'):
        fig.savefig(DATA / f'g_gap_histograms.{ext}', dpi=160, bbox_inches='tight')
    plt.close(fig)
    with (DATA / 'g_gap_histograms.csv').open('w', newline='') as f:
        writer = csv.DictWriter(f, fieldnames=rows[0].keys())
        writer.writeheader()
        writer.writerows(rows)
    with (DATA / 'g_gap_histograms_meta.json').open('w') as f:
        json.dump(meta, f, indent=2)
        f.write('\n')
    print(json.dumps(meta, indent=2))

if __name__ == '__main__':
    main()
