"""Structural tests for the Stark span certificate. Run python3 -BO test_stark_spans.py."""
from math import gcd
from unittest import TestCase, main

import numpy as np
from flint import fmpz_poly as Poly

from formula_orbit import divisors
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
