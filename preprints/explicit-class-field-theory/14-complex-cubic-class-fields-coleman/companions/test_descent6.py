"""Cross-check the general moment formula and reject altered correlation data."""
import unittest
from math import comb

import numpy as np
from flint import acb, ctx, fmpz_mat

from descend6 import candidate, verify
from verify_transfer6 import prime


class TestMomentLattices(unittest.TestCase):
    def test_difference_index(self):
        for p in filter(prime, range(2, 44)):
            for r in range(p):
                with self.subTest(p=p, moments=r):
                    # (X-1)^(r+1) mod X^p-1, including the wrap at r=p-1.
                    v = [0]*p
                    for i in range(r+2):
                        v[i % p] += (-1)**(r+1-i)*comb(r+1, i)
                    self.assertEqual(sum(v), 0)
                    for d in range(1, r+1):
                        self.assertEqual(sum(k**d*a for k, a in enumerate(v)) % p, 0)
                    # Delete the zero label and one redundant translate.
                    rows = [(v[i:]+v[:i])[1:] for i in range(p-1)]
                    self.assertEqual(abs(fmpz_mat(rows).det()), p**r)


class TestCorrelations(unittest.TestCase):
    def test_perturbations(self):
        with ctx.workprec(384):
            # For the two primitive sixth roots the exact autocorrelations
            # are -1 and 2. This example needs no elliptic gamma input.
            u = (1+acb(-3).sqrt())/2
            row = np.array([u, 1/u], dtype=object)
            corr = candidate([row]*5)
            self.assertEqual(corr[0, 0].tolist(), [[-1, 0, 0], [2, 0, 0]])
            self.assertEqual(verify(corr, row.shape), 1)
            for pair in ((0, 0), (1, 0), (2, 0), (1, 1)):
                with self.subTest(pair=pair):
                    altered = dict(corr)
                    altered[pair] = corr[pair].copy()
                    altered[pair][0, 0] += 1
                    with self.assertRaisesRegex(ArithmeticError, "norm identity|same candidate"):
                        verify(altered, row.shape)


if __name__ == "__main__":
    unittest.main()
