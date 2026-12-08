#!/usr/bin/env python3
"""Export exact integer and modulo-n distances for every repeat occurrence pair.

Scalar labels for the null corpus are inherited positional labels, not logarithms
of its synthetic coordinates. The shortest cyclic distance is a displacement
in Z/nZ; it is not the distance between two pattern strings.
"""
import argparse
import collections
import csv
import gzip
import json
import math
import re
from pathlib import Path

N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141


def hexf(value):
    return ('-' if value < 0 else '') + '0x' + format(abs(value), 'x')


def scalar_hex(value):
    if not isinstance(value, str) or not re.fullmatch(r'(?:0[xX])?[0-9a-fA-F]{1,64}', value):
        raise ValueError('invalid scalar hex')
    return int(value, 16)


def parse_scalar(side, specs, match_length):
    component = side['component_id']
    if not isinstance(component, str) or component not in specs:
        raise ValueError('unknown component')
    spec = specs[component]
    if str(side['walk_id']) != spec['walk_id']:
        raise ValueError('walk identity does not match manifest')
    start = scalar_hex(side['start_scalar_hex'])
    offset = side['bit_offset']
    absolute = scalar_hex(side['abs_scalar_hex'])
    if not isinstance(offset, int) or isinstance(offset, bool) or offset + match_length > int(spec['bit_length']):
        raise ValueError('invalid offset or match extends past component')
    if start != scalar_hex(spec['start_scalar_hex']):
        raise ValueError('starting scalar does not match manifest')
    if not (0 <= start < N and 0 <= absolute < N and offset >= 0):
        raise ValueError('scalar or offset out of range')
    if (start + offset) % N != absolute:
        raise ValueError('absolute scalar inconsistent with start and offset')
    return start, offset, absolute


def run(input_path, output_path, kind, manifest_path):
    with manifest_path.open(newline='') as mf:
        manifest = list(csv.DictReader(mf, delimiter='\t'))
    specs = {row['component_id']: row for row in manifest}
    if not manifest or len(specs) != len(manifest) or any(not key for key in specs):
        raise ValueError('invalid or duplicate manifest components')
    fields = ['length_bits', 'pattern_bits', 'alternating_fraction', 'pair_type',
              'left_walk_id', 'left_component_id', 'left_start_scalar_hex', 'left_bit_offset', 'left_absolute_scalar_hex',
              'right_walk_id', 'right_component_id', 'right_start_scalar_hex', 'right_bit_offset', 'right_absolute_scalar_hex',
              'integer_difference_right_minus_left_decimal', 'integer_absolute_distance_decimal',
              'directed_delta_mod_n_hex', 'shortest_signed_cyclic_displacement_decimal',
              'shortest_signed_cyclic_displacement_hex', 'shortest_cyclic_distance_decimal', 'shortest_cyclic_distance_hex']
    counts = collections.Counter()
    ranges = {}
    with gzip.open(input_path, 'rt', newline='') as source, gzip.open(output_path, 'wt', newline='') as dest:
        writer = csv.DictWriter(dest, fieldnames=fields, delimiter='\t', lineterminator='\n')
        writer.writeheader()
        for line in source:
            record = json.loads(line)
            a, b = record['left'], record['right']
            match_length = record['length_bits']
            pattern = record['pattern_bits']
            fraction = record['alternating_fraction']
            if not isinstance(match_length, int) or isinstance(match_length, bool) or match_length < 2:
                raise ValueError('invalid match length')
            if not isinstance(pattern, str) or len(pattern) != match_length or set(pattern) - {'0', '1'}:
                raise ValueError('invalid pattern bits')
            expected_fraction = sum(x != y for x, y in zip(pattern, pattern[1:])) / (match_length - 1)
            if not isinstance(fraction, (int, float)) or not math.isclose(fraction, expected_fraction, rel_tol=1e-12, abs_tol=1e-12):
                raise ValueError('invalid alternating fraction')
            sa, oa, aa = parse_scalar(a, specs, match_length)
            sb, ob, ab = parse_scalar(b, specs, match_length)
            plain = ab - aa
            modular = plain % N
            cyclic = modular if modular <= N // 2 else modular - N
            magnitude = abs(cyclic)
            if record.get('delta_mod_n_hex') is not None and scalar_hex(record['delta_mod_n_hex']) != modular:
                raise ValueError('recorded delta does not match actual scalars')
            same = a['component_id'] == b['component_id']
            if same and (sa != sb or record.get('distance_bits') != ob - oa or oa == ob):
                raise ValueError('within-component offset inconsistency')
            key = 'within_component' if same else 'cross_component'
            counts[key] += 1
            ranges.setdefault(key, []).append(magnitude)
            writer.writerow(dict(length_bits=record['length_bits'], pattern_bits=record['pattern_bits'],
              alternating_fraction=record['alternating_fraction'], pair_type=key,
              left_walk_id=a['walk_id'], left_component_id=a['component_id'], left_start_scalar_hex=f'{sa:064x}',
              left_bit_offset=oa, left_absolute_scalar_hex=f'{aa:064x}',
              right_walk_id=b['walk_id'], right_component_id=b['component_id'], right_start_scalar_hex=f'{sb:064x}',
              right_bit_offset=ob, right_absolute_scalar_hex=f'{ab:064x}',
              integer_difference_right_minus_left_decimal=plain, integer_absolute_distance_decimal=abs(plain),
              directed_delta_mod_n_hex=f'{modular:064x}', shortest_signed_cyclic_displacement_decimal=cyclic,
              shortest_signed_cyclic_displacement_hex=hexf(cyclic), shortest_cyclic_distance_decimal=magnitude,
              shortest_cyclic_distance_hex=hexf(magnitude)))
    return {'dataset': kind, 'source': str(input_path), 'output': str(output_path),
            'null_caveat': ('Null scalars are copied positional labels, not ECDLP scalars for the synthetic random values.' if kind == 'null' else None),
            'counts': dict(counts), 'ranges': {key: {'min': str(min(vals)), 'max': str(max(vals)),
              'distinct_cyclic_distances': len(set(vals)), 'count': len(vals)} for key, vals in ranges.items()}}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--input', required=True, type=Path)
    ap.add_argument('--output', required=True, type=Path)
    ap.add_argument('--summary', required=True, type=Path)
    ap.add_argument('--kind', required=True, choices=('real', 'null'))
    ap.add_argument('--manifest', required=True, type=Path)
    args = ap.parse_args()
    result = run(args.input, args.output, args.kind, args.manifest)
    args.summary.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(result, indent=2))

if __name__ == '__main__':
    main()
