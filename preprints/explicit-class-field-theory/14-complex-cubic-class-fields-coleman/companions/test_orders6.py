"""Cross-check dilation indices, tame products and residue tests independently."""
from itertools import product
from math import prod
import unittest

import numpy as np
from flint import fmpz_mat, nmod_mat, fmpz_poly as Poly

from anchor6 import scalar
from descend6 import TABLES, Q, RESIDUE
from local19 import E, PREC, valuation
from orders6 import close, no_common_zero
from tame_orders import local_order, moment_generator


class TestMomentOrders(unittest.TestCase):
    def test_dilation_index(self):
        for p in (3, 5, 7, 11, Q):
            n = p-1
            a = next(t for t in range(2, p*p)
                     if len({pow(t, j, p*p) for j in range(p*n)}) == p*n)
            # All subsets through p=11, and all four filters used at Q.
            for bits in product(range(2), repeat=n-1 if p != Q else 2):
                moments = [i+1 for i, t in enumerate(bits) if t]
                b = Poly([1])
                for i in moments:
                    b *= Poly([-a**i, 1])
                root, coeffs = moment_generator(p, moments)
                self.assertEqual(root, a)
                self.assertEqual(Poly(coeffs), b)
                row = [int(b[j]) for j in range(n)]
                for i in range(1, n):
                    self.assertEqual(sum(v*pow(a, k*i, p) for k, v in enumerate(row)) % p == 0,
                                     i in moments)
                det = abs(int(fmpz_mat([row[j:]+row[:j] for j in range(n)]).det()))
                self.assertEqual(det, prod(a**(n*i)-1 for i in moments))
                self.assertEqual(det % (p**len(moments)), 0)
                self.assertNotEqual(det % (p**(len(moments)+1)), 0)

    def test_balanced_support(self):
        for j, (pos, neg) in enumerate(TABLES):
            self.assertEqual(len(pos), len(neg))
            vanish = [i for i in range(1, E)
                      if sum(pow(t, i, Q) for t in pos) % Q ==
                      sum(pow(t, i, Q) for t in neg) % Q]
            self.assertTrue({1, 2}.issubset(vanish))
            if j == 0:
                self.assertEqual(vanish, [1, 2])

    def test_products(self):
        # Compare with direct generation, including involutions inside
        # and outside inertia, sparse layers and repeated summands.
        for n in (3, 4):
            i, j = np.indices((E, n))
            even = i % 2 == 0 if n % 2 else j % 2 == 0
            points = [(1, 0), (1, 2), (2, 1), (3, 0), (4, 2), (5, 0), (7, 1)]
            for bits in product(range(2), repeat=len(points)):
                start = {x for x, b in zip(points, bits) if b}
                support = np.zeros_like(even)
                support[0, 0] = True
                for x in start:
                    support[x] = True
                found = {(0, 0)}
                todo = list(found)
                while todo:
                    a, b = todo.pop()
                    for c, d in start:
                        pair = a+c, (b+d) % n
                        if a+c < E and pair not in found:
                            todo.append(pair)
                            found.add(pair)
                obtained = close(support, i, even)
                self.assertEqual(set(zip(*np.nonzero(obtained))), found)

    def test_common_zeros(self):
        P = Poly.cyclotomic(1)
        # At Q the factor beta-RESIDUE is allowed, its complement is not.
        x = scalar(-RESIDUE, 1)
        y = scalar(RESIDUE**2-1, RESIDUE, 1)
        self.assertTrue(no_common_zero([x], 1, P, Q))
        self.assertFalse(no_common_zero([y], 1, P, Q))
        self.assertTrue(no_common_zero([x, y], 1, P, Q))
        self.assertFalse(no_common_zero([scalar(0)], 1, P, Q))

    def test_higher_defects(self):
        # Exhaustive min-plus multiplication for C_6 with inertia of order 3.
        # Nonnegative edge lengths let us erase cycles from a shortest word.
        for defects in product(range(3), repeat=6):
            w = [3*a+i % 3 for i, a in enumerate(defects)]
            costs = [0]+w[1:]
            for _ in range(4):
                costs = [min(costs[k], *(costs[(k-i) % 6]+w[i] for i in range(6)))
                         for k in range(6)]
            b, length, conductor = local_order([6], 3, [1], defects)
            self.assertEqual([3*a+i % 3 for i, a in enumerate(b)], costs)
            self.assertEqual(length, sum(b))
            missing = [j for i, c in enumerate(costs) for j in range(i % 3, c, 3)]
            self.assertEqual(conductor, max(missing, default=-1)+1)
        with self.assertRaisesRegex(ValueError, "homomorphism"):
            local_order([3], 2, [1], [0]*3)
        with self.assertRaisesRegex(ValueError, "surjective"):
            local_order([4], 4, [2], [0]*4)

    def test_two_conjugates(self):
        # Split cotangent spaces. Test all cyclic orbits of length three
        # at p=5, including vectors with zeros in some factors.
        p, e, n = 5, 4, 3
        for row in product(range(p), repeat=n):
            orbit = [row[i:]+row[:i] for i in range(n)]
            if nmod_mat(orbit, p).rank() != n:
                continue
            divided = [[a*pow(b, e-1, p) % p for a, b in zip(x, y)]
                       for x in orbit for y in orbit]
            self.assertEqual(nmod_mat(divided, p).rank(), n)

    def test_power_images(self):
        # Two copies of F_p[z]/(z^e) with inertia z -> t*z and a swap.
        # Generate the actual algebra by successive products.
        p, e = 5, 4
        one = (1, 0, 0, 0)*2

        def mul(x, y):
            return tuple(sum(x[b+i]*y[b+j-i] for i in range(j+1)) % p
                         for b in (0, e) for j in range(e))

        for c in (1, 2, 4):
            gens = [(1, t, 0, 0, c, 0, 0, 0) for t in range(1, p)]
            gens += [x[e:]+x[:e] for x in gens]
            powers = [one]*len(gens)
            for n in range(1, 2*p+1):
                powers = [mul(x, y) for x, y in zip(gens, powers)]
                basis = [one]
                for x in basis:
                    for y in powers:
                        z = mul(x, y)
                        if nmod_mat(basis+[z], p).rank() > len(basis):
                            basis.append(z)
                separated = pow(c, n, p) != 1
                expected = 1+int(separated)+(2*(e-1) if n % p else 0)
                self.assertEqual(len(basis), expected)

    def test_transform(self):
        # On two cyclic groups of order two, the full integral transform
        # is just a signed sum in each coordinate.
        x = np.zeros((4, 3), dtype=np.int64)
        h = np.array([[1, 1, 1, 1], [1, -1, 1, -1], [1, 1, -1, -1],
                      [1, -1, -1, 1]], dtype=np.int64)
        x[:, 0] = h @ np.array([1, Q**2, 0, Q**(PREC-1)])
        self.assertEqual(valuation(x, (2, 2)).ravel().tolist(), [0, 2, PREC, PREC-1])


if __name__ == "__main__":
    unittest.main()
