import json
import pathlib
import subprocess
import tempfile
import unittest

ROOT = pathlib.Path(__file__).parent

class PatternAnalysisTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.exe = pathlib.Path(cls.tmp.name) / 'analyze'
        subprocess.run(['g++', '-O3', '-std=c++17', str(ROOT/'fixed_reference_patterns.cpp'), '-o', str(cls.exe)], check=True)

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def test_exact_packed_counts_runs_and_lags(self):
        s = '01001110110100101111110001010101101001101'
        raw = bytes(int((s + '0'*7)[i:i+8], 2) for i in range(0, len(s), 8))
        data = pathlib.Path(self.tmp.name)/'input.bin'
        data.write_bytes(raw)
        actual = json.loads(subprocess.check_output([str(self.exe), str(data), str(len(s)), '8']))
        self.assertEqual(actual['ones'], s.count('1'))
        for bit in '01':
            runs = [len(part) for part in s.split(str(1-int(bit))) if part]
            self.assertEqual(actual['runs'][bit]['count'], len(runs))
            self.assertEqual(actual['runs'][bit]['maximum'], max(runs))
        for lag in (1, 2, 3, 4, 8, 16, 32):
            self.assertEqual(actual['lags'][str(lag)]['mismatches'], sum(a != b for a,b in zip(s, s[lag:])))
        counts = {format(i, '08b'): 0 for i in range(256)}
        for i in range(len(s)-7): counts[s[i:i+8]] += 1
        self.assertEqual(actual['words']['8']['counts'], counts)

    def test_longer_patterns_and_word_lags(self):
        import random
        rng = random.Random(756)
        s = ''.join(str(rng.randrange(2)) for _ in range(251))
        data = pathlib.Path(self.tmp.name)/'long.bin'
        data.write_bytes(bytes(int((s + '0'*7)[i:i+8], 2) for i in range(0, len(s), 8)))
        actual = json.loads(subprocess.check_output([str(self.exe), str(data), str(len(s)), '24']))
        for lag in (1, 2, 3, 4, 8, 16, 32, 64, 128):
            self.assertEqual(actual['lags'][str(lag)]['mismatches'], sum(a != b for a,b in zip(s, s[lag:])))
        for width in (16, 24):
            counts = {}
            for i in range(len(s)-width+1):
                pattern = s[i:i+width]
                counts[pattern] = counts.get(pattern, 0) + 1
            expected = sorted(counts.items(), key=lambda item: (item[1], item[0]), reverse=True)[:20]
            self.assertEqual([(v['pattern'], v['count']) for v in actual['words'][str(width)]['top']], expected)

    def test_rejects_truncated_file(self):
        data = pathlib.Path(self.tmp.name)/'short.bin'
        data.write_bytes(b'\x00')
        self.assertNotEqual(subprocess.run([str(self.exe), str(data), '9', '8'], capture_output=True).returncode, 0)


class NullVarianceTest(unittest.TestCase):
    def test_overlap_variance_matches_enumeration(self):
        import itertools
        import math
        from scripts.walk_repeat.summarize_fixed_reference_patterns import null_word_moments
        pattern, n, q = '101', 5, 0.6
        mean = second = 0.0
        for bits in itertools.product('01', repeat=n):
            seq=''.join(bits)
            count=sum(seq[i:i+len(pattern)]==pattern for i in range(n-len(pattern)+1))
            probability=q**seq.count('1')*(1-q)**seq.count('0')
            mean+=count*probability
            second+=count*count*probability
        observed_mean, observed_var=null_word_moments(pattern,n,q)
        self.assertAlmostEqual(observed_mean,mean)
        self.assertAlmostEqual(observed_var,second-mean*mean)

if __name__ == '__main__': unittest.main()
