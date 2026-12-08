#!/usr/bin/env python3
import csv
import itertools
import json
from pathlib import Path
import random
import subprocess
import tempfile
import unittest

BINARY = str(Path(__file__).resolve().with_name('minimizer'))


def packed(bits):
    bits += '0' * (-len(bits) % 8)
    return bytes(int(bits[i:i+8], 2) for i in range(0, len(bits), 8))


def brute(walks, threshold):
    out = set()
    for i, a in enumerate(walks):
        for j in range(i, len(walks)):
            b = walks[j]
            for x in range(len(a)):
                for y in range(x+1 if i == j else 0, len(b)):
                    if x and y and a[x-1] == b[y-1]:
                        continue
                    n = 0
                    while x+n < len(a) and y+n < len(b) and a[x+n] == b[y+n]:
                        n += 1
                    if n >= threshold:
                        out.add((i, x, j, y, n))
    return out


class MinimizerTest(unittest.TestCase):
    def run_case(self, walks, threshold, passes):
        with tempfile.TemporaryDirectory() as tmp:
            tmp = Path(tmp)
            manifest = tmp/'walks.tsv'
            with manifest.open('w', newline='') as f:
                writer = csv.writer(f, delimiter='\t')
                writer.writerow(['walk_id','component_id','path','bit_offset','bit_length','start_scalar_hex'])
                for i, bits in enumerate(walks):
                    # Prefix exercises unaligned physical bit offsets.
                    path = tmp / f'{i}.bin'
                    path.write_bytes(packed('101'+bits))
                    writer.writerow([i, f'comp{i}', path, 3, len(bits), '1'])
            target = tmp/'result.jsonl'
            subprocess.run([BINARY, str(manifest), str(threshold), str(target), str(passes)], check=True, capture_output=True)
            rows = [json.loads(row) for row in target.read_text().splitlines()]
            result = {(int(r['left']['walk_id']), r['left']['bit_offset'], int(r['right']['walk_id']), r['right']['bit_offset'], r['length_bits']) for r in rows}
            self.assertEqual(len(result), len(rows), 'duplicate output')
            self.assertEqual(result, brute(walks, threshold))
            for r in rows:
                a = walks[int(r['left']['walk_id'])]; x = r['left']['bit_offset']
                b = walks[int(r['right']['walk_id'])]; y = r['right']['bit_offset']
                self.assertEqual(r['pattern_bits'], a[x:x+r['length_bits']])
                self.assertEqual(r['pattern_bits'], b[y:y+r['length_bits']])
    def test_planted_and_periodic(self):
        rng = random.Random(12)
        for case in range(15):
            seed = ''.join(rng.choice('01') for _ in range(38))
            prefix = ''.join(rng.choice('01') for _ in range(13))
            walks = [prefix+seed+'0101'*12, '11'+seed+'01'*16,
                     ('0' if case%2 else '1')*36]
            for passes in (1, 3):
                self.run_case(walks, 32+case%8, passes)
    def test_rejects_malformed_input(self):
        with tempfile.TemporaryDirectory() as d:
            d = Path(d)
            bits = d/'walk.bin'
            bits.write_bytes(bytes(8))
            manifest = d/'manifest.tsv'
            def run(row, threshold='32'):
                manifest.write_text('walk_id\tcomponent_id\tpath\tbit_offset\tbit_length\tstart_scalar_hex\n'+row+'\n')
                return subprocess.run([BINARY, str(manifest), threshold, str(d/'out.jsonl')], capture_output=True)
            self.assertNotEqual(run(f'1\tcomponent\t{bits}\t0\t64\t1', '32junk').returncode, 0)
            self.assertNotEqual(run(f'1\tcomponent\t{bits}\t-1\t64\t1').returncode, 0)
            self.assertNotEqual(run(f'1\tcomponent\t{bits}\t0\t64\t1x2').returncode, 0)
            self.assertNotEqual(run(f'1\t\t{bits}\t0\t64\t1').returncode, 0)

    def test_all_equal(self):
        self.run_case(['0'*45, '0'*43], 32, 2)

if __name__ == '__main__':
    unittest.main()
