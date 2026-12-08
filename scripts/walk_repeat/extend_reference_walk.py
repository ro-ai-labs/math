#!/usr/bin/env python3
"""Extend a packed fixed-x(G) walk using verified, resumable OpenSSL chunks."""
import argparse
import concurrent.futures
import fcntl
import hashlib
import json
import os
import pathlib
import subprocess
import time


def digest(path):
    h = hashlib.sha256()
    with path.open('rb') as f:
        for b in iter(lambda: f.read(1024 * 1024), b''):
            h.update(b)
    return h.hexdigest()


def atomic_json(path, obj):
    tmp = path.with_suffix(path.suffix + '.partial')
    tmp.write_text(json.dumps(obj, indent=2, sort_keys=True) + '\n')
    os.replace(tmp, path)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--exe', default='/tmp/reference_walk')
    parser.add_argument('--prefix', required=True)
    parser.add_argument('--prefix-sha256', required=True)
    parser.add_argument('--prefix-bits', type=int, required=True)
    parser.add_argument('--bits', type=int, required=True)
    parser.add_argument('--directory', required=True)
    parser.add_argument('--chunk', type=int, default=10_000_000)
    parser.add_argument('--workers', type=int, default=16)
    a = parser.parse_args()
    if (a.prefix_bits < 8 or a.bits <= a.prefix_bits or a.chunk < 8 or
        any(v % 8 for v in (a.prefix_bits, a.bits, a.chunk)) or a.workers < 1):
        parser.error('prefix, total and chunk must be positive multiples of 8; total > prefix')
    prefix, exe = pathlib.Path(a.prefix).resolve(), pathlib.Path(a.exe).resolve()
    root = pathlib.Path(a.directory).resolve()
    root.mkdir(parents=True, exist_ok=True)
    lock = (root / 'run.lock').open('w')
    fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
    if prefix.stat().st_size != a.prefix_bits // 8 or digest(prefix) != a.prefix_sha256:
        raise ValueError('prefix length or SHA-256 does not match')
    config = {'prefix': str(prefix), 'prefix_sha256': a.prefix_sha256,
              'prefix_bits': a.prefix_bits, 'total_bits': a.bits, 'chunk_bits': a.chunk,
              'generator_sha256': digest(exe), 'first_scalar': 1,
              'rule': 'bit[i] = 1 iff x((1+i)G) > x(G)', 'bit_order': 'MSB-first'}
    meta = root / 'metadata.json'
    if meta.exists() and json.loads(meta.read_text()) != config:
        raise ValueError('existing metadata mismatch')
    atomic_json(meta, config)
    blocks = root / 'blocks'
    blocks.mkdir(exist_ok=True)
    sizes = [min(a.chunk, a.bits - i) for i in range(a.prefix_bits, a.bits, a.chunk)]
    start = time.monotonic()

    def generate(i):
        path = blocks / f'{i:06d}.bin'
        checksum = blocks / f'{i:06d}.sha256'
        size = sizes[i]
        if path.exists() and checksum.exists():
            if path.stat().st_size == size // 8 and digest(path) == checksum.read_text().strip():
                return i, False
            raise ValueError(f'corrupt completed chunk: {path}')
        tmp = blocks / f'{i:06d}.partial'
        subprocess.run([str(exe), str(a.prefix_bits + 1 + i * a.chunk), str(size), str(tmp)], check=True)
        if tmp.stat().st_size != size // 8:
            raise ValueError(f'wrong chunk size: {tmp}')
        chunk_hash = digest(tmp)
        os.replace(tmp, path)
        checksum_tmp = blocks / f'{i:06d}.sha256.partial'
        checksum_tmp.write_text(chunk_hash + '\n')
        os.replace(checksum_tmp, checksum)
        return i, True

    generated = 0
    with concurrent.futures.ThreadPoolExecutor(max_workers=a.workers) as pool:
        for done, (_, is_new) in enumerate(pool.map(generate, range(len(sizes))), 1):
            generated += is_new
            if done % 10 == 0 or done == len(sizes):
                elapsed = time.monotonic() - start
                print(f'chunks {done}/{len(sizes)} newly_generated={generated} elapsed={elapsed:.1f}s', flush=True)
    result, tmp = root / 'g-reference.bits', root / 'g-reference.partial'
    h = hashlib.sha256()
    with tmp.open('wb') as out:
        for src in [prefix] + [blocks / f'{i:06d}.bin' for i in range(len(sizes))]:
            with src.open('rb') as f:
                for data in iter(lambda: f.read(1024 * 1024), b''):
                    out.write(data)
                    h.update(data)
    if tmp.stat().st_size != a.bits // 8 or digest(tmp) != h.hexdigest():
        raise ValueError('assembled output failed independent readback')
    os.replace(tmp, result)
    completion = {'bits': a.bits, 'bytes': a.bits // 8, 'sha256': h.hexdigest(),
                  'new_chunks': len(sizes), 'elapsed_seconds': round(time.monotonic() - start, 1),
                  'verification': 'prefix and each chunk SHA-256 checked; assembled bytes re-read and SHA-256 compared; generator checks 66 scalar multiples per chunk'}
    atomic_json(root / 'completion.json', completion)
    print(json.dumps(completion), flush=True)

if __name__ == '__main__':
    main()
