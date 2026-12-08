#!/usr/bin/env python3
"""Convert archived change bits to actual x-coordinate comparison bits.

Input virtual JSON has streams with contiguous MSB-first change-bit segments.
The TSV of anchor scalars uses the centered-walk layout of this workspace.
The first comparison is independently calculated with OpenSSL. Output files
are packed MSB-first; every m changes yield m+1 comparisons.
"""
import argparse
import csv
import json
import mmap
from pathlib import Path

import numpy as np
from cryptography.hazmat.primitives.asymmetric import ec

N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141


def first_comparison(scalar):
    a = scalar % N
    b = (scalar + 1) % N
    if not a or not b:
        raise ValueError('walk touches the identity at its first comparison')
    x0 = ec.derive_private_key(a, ec.SECP256K1()).public_key().public_numbers().x
    x1 = ec.derive_private_key(b, ec.SECP256K1()).public_key().public_numbers().x
    return int(x1 > x0)


def xprefix(byte):
    byte ^= byte >> 1
    byte ^= byte >> 2
    return byte ^ (byte >> 4)


PREFIX = np.array([xprefix(i) for i in range(256)], dtype=np.uint8)
PARITY = np.array([i.bit_count() & 1 for i in range(256)], dtype=np.uint8)


def convert(spec, start_scalar, output, chunk_bytes=1 << 20):
    segments = spec['segments']
    if any(int(s['bit_length']) % 8 for s in segments[:-1]):
        raise ValueError('non-final segment length must be byte-aligned')
    init = prior = first_comparison(start_scalar)
    total = sum(int(s['bit_length']) for s in segments)
    if total < 0:
        raise ValueError('negative stream length')
    with open(output, 'wb') as out:
        for seg in segments:
            bit_start = int(seg.get('start_bit', 0))
            size = int(seg['bit_length'])
            if bit_start < 0 or size < 0:
                raise ValueError('negative source span')
            with open(seg['path'], 'rb') as src, mmap.mmap(src.fileno(), 0, access=mmap.ACCESS_READ) as mm:
                if bit_start + size > len(mm) * 8:
                    raise ValueError('source span exceeds file')
                full = size // 8
                q, shift = divmod(bit_start, 8)
                for offset in range(0, full, chunk_bytes):
                    count = min(chunk_bytes, full - offset)
                    raw = np.frombuffer(mm, dtype=np.uint8, count=count, offset=q+offset).copy()
                    if shift:
                        # Read the following byte only where it exists; absent padding is zero.
                        nxt = np.zeros(count, dtype=np.uint8)
                        available = min(count, max(0, len(mm)-(q+offset+1)))
                        if available:
                            nxt[:available] = np.frombuffer(mm, dtype=np.uint8, count=available, offset=q+offset+1)
                        raw = ((raw.astype(np.uint16) << shift) | (nxt >> (8-shift))).astype(np.uint8)
                    parity = np.bitwise_xor.accumulate(PARITY[raw])
                    before = np.empty(count, dtype=np.uint8)
                    before[0] = prior
                    if count > 1:
                        before[1:] = parity[:-1] ^ prior
                    recovered = PREFIX[raw] ^ (before * np.uint8(255))
                    leading = np.empty(count, dtype=np.uint8)
                    leading[0] = prior
                    if count > 1:
                        leading[1:] = recovered[:-1] & 1
                    result = (leading << 7) | (recovered >> 1)
                    out.write(result.tobytes())
                    prior = int(recovered[-1] & 1)
                rem = size % 8
                if rem:
                    byte = prior << 7
                    for i in range(rem):
                        pos = bit_start + 8*full + i
                        change = (mm[pos//8] >> (7-pos%8)) & 1
                        prior ^= change
                        byte |= prior << (6-i)
                    out.write(bytes([byte]))
    # If change count is a multiple of eight, b_m is still pending.
    if total % 8 == 0:
        with open(output, 'ab') as out:
            out.write(bytes([prior << 7]))
    return {'change_bits': total, 'comparison_bits': total+1, 'first_comparison': init}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--virtual', required=True, type=Path)
    ap.add_argument('--anchors', required=True, type=Path)
    ap.add_argument('--output-dir', required=True, type=Path)
    ap.add_argument('--manifest', required=True, type=Path)
    args = ap.parse_args()
    specs = json.loads(args.virtual.read_text())['streams']
    anchors = {}
    with args.anchors.open(newline='') as f:
        for row in csv.DictReader(f, delimiter='\t'):
            i = int(row['walk'])
            anchors[str(i if i <= 119 else i+1)] = int(row['anchor_hex'], 16)
    args.output_dir.mkdir(parents=True, exist_ok=True)
    rows = []
    for spec in specs:
        seed = spec['identity']
        name = spec['name']
        base = (1 if name == 'G-positive' else -499999999) if seed == '120' else anchors[seed] - 500000000
        base %= N
        path = args.output_dir / (name + '.bin')
        info = convert(spec, base, path)
        rows.append(dict(walk_id=seed, component_id=name, path=str(path.resolve()), bit_offset=0,
                         bit_length=info['comparison_bits'], start_scalar_hex=f'{base:064x}'))
        print(json.dumps({'stream': name, **info}), flush=True)
    with args.manifest.open('w', newline='') as f:
        writer = csv.DictWriter(f, fieldnames=['walk_id','component_id','path','bit_offset','bit_length','start_scalar_hex'], delimiter='\t')
        writer.writeheader()
        writer.writerows(rows)

if __name__ == '__main__':
    main()
