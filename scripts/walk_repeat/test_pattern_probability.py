import collections
from fractions import Fraction
import gzip
import itertools
import json
import math
from pathlib import Path
import tempfile
import unittest
import comparison_pattern_probability as cp

class PatternProbabilityTest(unittest.TestCase):
    def test_exact_against_small_permutations(self):
        for n in range(1,8):
            c=collections.Counter(''.join(str(int(b>a)) for a,b in zip(p,p[1:]))
                                  for p in itertools.permutations(range(n+1)))
            for pat,count in c.items():
                self.assertEqual(cp.probability(pat),Fraction(count,math.factorial(n+1)))
    def test_prefix_events_and_duplicate_strings(self):
        with tempfile.TemporaryDirectory() as d:
            path=Path(d)/'records.jsonl.gz'
            with gzip.open(path,'wt') as f:
                for pattern in ['0','00','01','10','0']:
                    f.write(json.dumps({'pattern_bits':pattern})+'\n')
            r=cp.summary(path)
            self.assertEqual(r['distinct_patterns'],4)
            self.assertEqual(r['prefix_minimal_patterns'],2)
            self.assertEqual(Fraction(int(r['probability_exact_numerator']),
                                      int(r['probability_exact_denominator'])),Fraction(5,6))
    def test_invalid_pattern(self):
        for s in ('','0?1'):
            with self.assertRaises(ValueError):cp.probability(s)

if __name__=='__main__':unittest.main()
