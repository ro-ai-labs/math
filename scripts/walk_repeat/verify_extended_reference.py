#!/usr/bin/env python3
"""Independently verify assembled fixed-G bits against prefix and chunk hashes."""
import argparse
import datetime
import hashlib
import json
import os
import pathlib
import time


def main():
    p = argparse.ArgumentParser()
    p.add_argument('--directory', required=True)
    p.add_argument('--wait', action='store_true')
    p.add_argument('--poll-seconds', type=int, default=60)
    args = p.parse_args()
    if args.poll_seconds < 1:
        p.error('poll-seconds must be positive')
    root = pathlib.Path(args.directory)
    completion_path = root / 'completion.json'
    if args.wait:
        print('Waiting for completion.json before verification.', flush=True)
        while not completion_path.is_file():
            time.sleep(args.poll_seconds)
    completion = json.loads(completion_path.read_text())
    meta = json.loads((root / 'metadata.json').read_text())
    target = root / 'g-reference.bits'
    status = root / 'independent-verification.json'
    status.unlink(missing_ok=True)
    prefix_bits, total_bits, chunk_bits = (meta[k] for k in ('prefix_bits', 'total_bits', 'chunk_bits'))
    if (prefix_bits < 8 or total_bits <= prefix_bits or chunk_bits < 8 or
        any(k % 8 for k in (prefix_bits, total_bits, chunk_bits))):
        raise ValueError('invalid metadata lengths')
    chunks = (total_bits - prefix_bits + chunk_bits - 1) // chunk_bits
    if (completion['bits'] != total_bits or completion['bytes'] != total_bits // 8 or
        completion['new_chunks'] != chunks or target.stat().st_size != total_bits // 8):
        raise ValueError('completion, metadata, or assembled length mismatch')
    combined = hashlib.sha256()
    def segment(f, size):
        h = hashlib.sha256()
        while size:
            data = f.read(min(size, 1024 * 1024))
            if not data:
                raise ValueError('assembled file ended early')
            size -= len(data)
            h.update(data)
            combined.update(data)
        return h.hexdigest()
    with target.open('rb') as f:
        if segment(f, prefix_bits // 8) != meta['prefix_sha256']:
            raise ValueError('assembled prefix does not match original prefix hash')
        left = total_bits - prefix_bits
        for i in range(chunks):
            bits = min(left, chunk_bits)
            expected = (root / 'blocks' / f'{i:06d}.sha256').read_text().strip()
            if segment(f, bits // 8) != expected:
                raise ValueError(f'assembled segment {i} does not match its saved chunk hash')
            left -= bits
        if f.read(1):
            raise ValueError('unexpected trailing bytes in assembled file')
    full_hash = combined.hexdigest()
    if full_hash != completion['sha256']:
        raise ValueError('assembled SHA-256 does not match completion record')
    report = {'verified': True, 'bits': total_bits, 'bytes': total_bits // 8,
              'segments_compared': chunks, 'prefix_sha256': meta['prefix_sha256'],
              'sha256': full_hash, 'utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
              'method': 'hashed prefix and each assembled segment against saved generation hashes; checked full SHA-256 and length'}
    temp = root / 'independent-verification.json.partial'
    temp.write_text(json.dumps(report, indent=2, sort_keys=True) + '\n')
    os.replace(temp, status)
    print(json.dumps(report), flush=True)

if __name__ == '__main__':
    main()
