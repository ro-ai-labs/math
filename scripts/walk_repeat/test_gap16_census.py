#!/usr/bin/env python3
"""Compare parallel gap census against a brute-force bit-string reference."""
import collections
import csv
import math
from pathlib import Path
import random
import subprocess
import tempfile
import unittest


class CensusTest(unittest.TestCase):
    def test_exact_gaps(self):
        source = Path(__file__).with_name('gap16_census.cpp')
        rng = random.Random(437)
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory)
            executable = path / 'gap16-census'
            subprocess.run(['g++', '-O3', '-std=c++17', '-pthread', str(source), '-o', str(executable)], check=True)
            for n in (16, 17, 31, 255, 1001, 10000):
                bits = [rng.randrange(2) for _ in range(n)] if n != 1001 else [0] * n
                data = bytearray([255] * ((n + 7) // 8))
                for i, b in enumerate(bits):
                    if not b:
                        data[i // 8] &= ~(1 << (7 - i % 8))
                (path / 'in').write_bytes(data)
                expected = collections.defaultdict(list)
                for j in range(n - 15):
                    expected[''.join(map(str, bits[j:j + 16]))].append(j)
                for threads in (1, 3, 7):
                    subprocess.run([str(executable), str(path / 'in'), str(n), str(path / 'out'), str(threads)], check=True, stderr=subprocess.DEVNULL)
                    with (path / 'out').open() as f:
                        seen = 0
                        for row in csv.DictReader(f):
                            occurrences = expected.get(row['pattern'], [])
                            self.assertEqual(int(row['count']), len(occurrences))
                            if occurrences:
                                self.assertEqual(int(row['first_bit_offset']), occurrences[0])
                                self.assertEqual(int(row['last_bit_offset']), occurrences[-1])
                                seen += len(occurrences)
                            if len(occurrences) > 1:
                                gaps = [b - a for a, b in zip(occurrences, occurrences[1:])]
                                self.assertEqual(int(row['gap_count']), len(gaps))
                                self.assertEqual(int(row['min_gap']), min(gaps))
                                self.assertEqual(int(row['max_gap']), max(gaps))
                                self.assertEqual(int(row['sum_gap_squared']), sum(g*g for g in gaps))
                                mean = sum(gaps) / len(gaps)
                                std = math.sqrt(sum((g - mean)**2 for g in gaps) / len(gaps))
                                self.assertTrue(math.isclose(float(row['gap_mean']), mean, rel_tol=1e-14))
                                self.assertTrue(math.isclose(float(row['population_std']), std, rel_tol=1e-14, abs_tol=1e-14))
                        self.assertEqual(seen, n - 15)


if __name__ == '__main__':
    unittest.main()
