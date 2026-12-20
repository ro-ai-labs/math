"""Structural tests for the Stark span certificate. Run python3 -BO test_stark_spans.py."""
from math import gcd
from unittest import TestCase, main

import numpy as np
from flint import fmpz_poly as Poly, nmod_mat

from formula_orbit import divisors
from stark_index import index
from stark_orbits import grids, orbits
from verify_stark_spans import (characters, correlations, direct, fourier_index,
                                minor_test, quadratic)


class SpanTests(TestCase):
    def test_ray_action(self):
        for r in range(1, 7):
            for grid in grids(r):
                values = np.arange(len(grid.rows)).reshape(grid.dims)
                for a in (-1, 2, 3):
                    for b in (-2, 3):
                        lhs = grid.translate(grid.translate(values, a), b)
                        self.assertTrue(np.array_equal(lhs, grid.translate(values, a*b)))
                # Count repeated translations even when residues coincide.
                actual = list(quadratic(grid, values))
                expected = [values]+[values*grid.translate(values, s*a)
                                     for a in divisors(6) for s in (1, -1) if s*a != -1]
                self.assertCountEqual([x.tobytes() for x in actual],
                                      [x.tobytes() for x in expected])

    def test_minor_bound(self):
        # A nonreal cyclotomic factor. Neither of the last two columns
        # by itself gives the full lattice, but together they suffice.
        P = Poly.cyclotomic(3)
        z, e, t = Poly(), Poly([1]), Poly([0, 1])
        for a in range(2, 7):
            for b in range(2, 7):
                data = [(e, z, z), (z, t, z), (z, z, a*e), (z, z, b*t)]
                self.assertEqual(minor_test(data, P, 1), gcd(a, b) == 1)
        for bad in (0, 2, 9):
            with self.assertRaises(ArithmeticError):
                minor_test([(e, z, z), (z, e, z), (z, z, e)], P, bad)

    def test_tame_degree_twelve(self):
        # Work modulo p^2 in two copies of Z[i,t]/(i^2+1,t^3-p).
        # Each pair of integers is a Gaussian coefficient and the
        # coefficient order is t-degree first, then the two factors.
        for p in (7, 19, 31):
            q = p*p
            omega = next(i for i in range(2, q) if (i*i+i+1) % q == 0)
            zero, one, imag = (0, 0), (1, 0), (0, 1)

            def times(a, b):
                return ((a[0]*b[0]-a[1]*b[1]) % q, (a[0]*b[1]+a[1]*b[0]) % q)

            def product(x, y):
                result = [zero]*6
                for i, a in enumerate(x):
                    for j in range(i % 2, 6, 2):
                        k = i//2+j//2
                        pos = 2*(k % 3)+i % 2
                        v = times(a, y[j])
                        result[pos] = tuple((u+p**(k//3)*w) % q for u, w in zip(result[pos], v))
                return result

            def sigma(x):
                out = []
                for i in range(3):
                    a, b = x[2*i:2*i+2]
                    out.extend(times(z, (omega**i, 0)) for z in (b, (a[0], -a[1])))
                return out

            def local_index(values):
                lattice = [list(sum(v, ())) for v in values]
                lattice.extend([q*int(i == j) for j in range(12)] for i in range(12))
                return index(lattice)

            for c, d in ((imag, 1), (imag, -1), (imag, 0), (one, 1)):
                # W = C(1+zt)/(1-zt) where C=(i,c) and z=(i,di).
                # Terms from degree six on vanish modulo p^2.
                unit = [one, one]+[zero]*4
                a = [imag, c]+[zero]*4
                zt = [zero, zero, imag, (0, d), zero, zero]
                W = a[:]
                for _ in range(5):
                    a = product(a, zt)
                    W = [tuple((u+2*v) % q for u, v in zip(x, y)) for x, y in zip(W, a)]
                orbit = [W]
                for _ in range(11):
                    orbit.append(sigma(orbit[-1]))
                self.assertEqual(sigma(orbit[-1]), W)
                self.assertEqual(product(orbit[0], orbit[6]), unit)
                cubic = product(product(orbit[1], orbit[1]), orbit[6])
                full = [unit]+orbit+[product(x, y) for x in orbit for y in orbit]
                self.assertEqual(local_index(full), p if c == imag and d else 1)
                self.assertEqual(local_index(full+[cubic]), 1)
                if c == imag:
                    short = orbit+[product(x, x) for x in orbit]+[product(x, sigma(x))
                                                                   for x in orbit]
                    self.assertEqual(local_index(short+[cubic]), 1)

    def test_split_plane(self):
        # The quadratic criterion fails with a split faithful plane.
        for p in (73, 97, 193):
            d = next(a for a in range(2, p) if pow(a, 4, p) == p-1)
            i = d*d % p
            omega = next(a for a in range(2, p) if pow(a, 3, p) == 1)
            c, x = [i, i, -i, -i], [1, d, 1, d]
            y = [-a*b*b*pow(2, -1, p) % p for a, b in zip(c, x)]

            def product(u, v):
                return [sum(u[4*j+k]*v[4*(r-j)+k] for j in range(r+1)) % p
                        for r in range(3) for k in range(4)]

            W = c+x+y
            orbit = [[W[4*r+(k+n) % 4]*pow(omega, r*n, p) % p
                      for r in range(3) for k in range(4)] for n in range(12)]
            one = [1]*4+[0]*8
            self.assertEqual(product(orbit[0], orbit[6]), one)
            pairs = [product(u, v) for u in orbit for v in orbit]
            rows = [one]+orbit+pairs
            self.assertEqual(nmod_mat(rows, p).rank(), 11)
            rows.extend(product(z, W) for z in pairs)
            self.assertEqual(nmod_mat(rows, p).rank(), 12)

    def test_integral_character_map(self):
        for grid, W in orbits(2, 1):
            self.assertEqual(direct(grid, W), ())
            self.assertGreater(characters(grid, W), 0)
            rows = list(correlations(grid, W, constant=True))
            # The first column fixes the anchor norm. Keep it unchanged.
            # Scaling the remaining columns leaves at most h independent
            # generators modulo a, and the lattice still contains aD.
            c, separate, joint = fourier_index(grid, rows)
            self.assertEqual((separate, joint), (1, 1))
            for a in (2, 3, 5):
                reduced = [rows[0]]+[a*x for x in rows[1:]]
                cc, ss, jj = fourier_index(grid, reduced)
                self.assertEqual(c, cc)
                self.assertGreater(jj, 1)
                self.assertEqual(a**(3*W.size) % jj, 0)
                self.assertEqual(a**(3*W.size) % ss, 0)


if __name__ == "__main__":
    main()
