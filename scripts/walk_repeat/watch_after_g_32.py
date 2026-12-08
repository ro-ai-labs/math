#!/usr/bin/env python3
"""Incrementally scan completed reference-walk blocks for the word after G.

Read source files only. Save resumable results separately as an atomic JSON
snapshot. A block is accepted only with its matching SHA-256 sidecar; scanning
stops at the first missing block. Each join is checked for all crossing starts.
"""
import argparse
import hashlib
import json
import mmap
import os
import time
from pathlib import Path


def value(data, start, width=32):
    byte, shift = divmod(start, 8)
    count = (shift + width + 7) // 8
    return (int.from_bytes(data[byte:byte + count], 'big') >>
            (count * 8 - shift - width)) & ((1 << width) - 1)


def hits(data, target):
    """Return every 32-bit match within a byte-aligned complete buffer."""
    pattern = f'{target:032b}'
    found = []
    for shift in range(8):
        anchor = int(pattern[shift:shift + 24], 2).to_bytes(3, 'big')
        cursor = 0
        while True:
            pos = data.find(anchor, cursor)
            if pos < 0:
                break
            start = pos * 8 - shift
            if start >= 0 and start + 32 <= len(data) * 8 and value(data, start) == target:
                found.append(start)
            cursor = pos + 1
    return sorted(found)


def save(path, state):
    offsets = state['hit_offsets']
    state['scalar_positions'] = [x + 1 for x in offsets]
    state['gaps'] = [b - a for a, b in zip(offsets, offsets[1:])]
    state['complete'] = state['processed_bits'] == state['total_bits']
    state['status'] = 'complete' if state['complete'] else 'partial; only the contiguous completed prefix is scanned'
    tmp = path.with_suffix(path.suffix + '.tmp')
    tmp.write_text(json.dumps(state, indent=2) + '\n')
    os.replace(tmp, path)


def run(meta_path, state_path):
    meta = json.loads(meta_path.read_text())
    prefix = Path(meta['prefix'])
    pbits, cbits, total = meta['prefix_bits'], meta['chunk_bits'], meta['total_bits']
    if pbits % 8 or cbits % 8 or pbits < 40 or cbits < 32 or total < pbits or (total-pbits) % cbits:
        raise ValueError('unsupported lengths; expected byte-aligned prefix and complete blocks')
    if state_path.exists():
        state = json.loads(state_path.read_text())
        if (state['prefix'] != str(prefix) or state['prefix_bits'] != pbits or
            state['chunk_bits'] != cbits or state['total_bits'] != total or
            state['prefix_sha256'] != meta['prefix_sha256'] or
            state['processed_bits'] != pbits + state['next_block'] * cbits):
            raise ValueError('saved state does not match metadata')
        target = int(state['pattern_bits'], 2)
    else:
        with prefix.open('rb') as f, mmap.mmap(f.fileno(), 0, access=mmap.ACCESS_READ) as mm:
            if len(mm) * 8 != pbits or hashlib.sha256(mm).hexdigest() != meta['prefix_sha256']:
                raise ValueError('prefix size or SHA-256 mismatch')
            target = value(mm, 1)
            state = {'prefix': str(prefix), 'prefix_sha256': meta['prefix_sha256'],
                     'prefix_bits': pbits, 'chunk_bits': cbits, 'total_bits': total,
                     'pattern_bits': f'{target:032b}', 'pattern_start_scalar': 2,
                     'hit_offsets': hits(mm, target), 'processed_bits': pbits,
                     'next_block': 0, 'tail_hex': bytes(mm[-4:]).hex(),
                     'note': 'bit offset i corresponds to scalar i+1; overlaps included; block hashes checked'}
        save(state_path, state)
    blockdir = meta_path.parent / 'blocks'
    while state['processed_bits'] < total:
        idx = state['next_block']
        path = blockdir / f'{idx:06d}.bin'
        digest = blockdir / f'{idx:06d}.sha256'
        if not path.exists() or not digest.exists():
            break
        data = path.read_bytes()
        if len(data) * 8 != cbits or hashlib.sha256(data).hexdigest() != digest.read_text().strip():
            raise ValueError(f'block {idx} size or SHA-256 mismatch')
        boundary = bytes.fromhex(state['tail_hex']) + data[:4]
        # 31 starts immediately before the join, tested once when block arrives.
        crossing = [state['processed_bits'] - 32 + i for i in range(1, 32)
                    if value(boundary, i) == target]
        inside = [state['processed_bits'] + i for i in hits(data, target)]
        state['hit_offsets'].extend(crossing + inside)
        state['hit_offsets'] = sorted(set(state['hit_offsets']))
        state['processed_bits'] += cbits
        state['next_block'] += 1
        state['tail_hex'] = data[-4:].hex()
        save(state_path, state)
    return state


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--metadata', type=Path, required=True)
    ap.add_argument('--state', type=Path, required=True)
    ap.add_argument('--poll-seconds', type=float, default=0, help='keep watching if positive')
    args = ap.parse_args()
    while True:
        state = run(args.metadata, args.state)
        print(json.dumps({'processed_bits': state['processed_bits'], 'total_bits': state['total_bits'],
                          'matches': len(state['hit_offsets']), 'complete': state['complete']}), flush=True)
        if not args.poll_seconds or state['complete']:
            break
        time.sleep(args.poll_seconds)


if __name__ == '__main__':
    main()
