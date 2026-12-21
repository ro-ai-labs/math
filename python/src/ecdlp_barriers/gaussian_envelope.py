"""Exact finite checks for the Gaussian maximum and both gaps in Paper 07.

The prefix state lives in SL_2(Z[i]/(2+2i)). All cocycle increments are in
units of 32, so the final sum is 4*K. The large-modulus argument is in
the manuscript. Its finite inputs are computed here, including all
coprime classes with 1 < norm(c) < 4096.
"""
from __future__ import annotations

from collections import Counter
from math import gcd

import numpy as np

from . import bianchi_knots as bk
from .bianchi_knots import (
    gauss_add as add, gauss_canon8, gauss_conj as conj, gauss_divmod_nearest,
    gauss_egcd, gauss_mul as mul, gauss_norm as norm, gauss_sub as sub,
)

ZERO, ONE, I = (0, 0), (1, 0), (0, 1)
UNITS = (ONE, (-1, 0), I, (0, -1))
LEVEL = (2, 2)
SMALL = (ONE, (1, 1), (2, 0))
# Pairs (d, v) represent k = d/v modulo the primary modulus.
S5 = (((-1, 0), ONE), (I, ONE), ((0, -1), ONE), (I, (2, 0)), ((0, -1), (2, 0)))
TWELVE = tuple((d, v) for v in SMALL for d in UNITS)
SHARP = tuple(pair for z in [(1, 2), (1, -2)] for pair in [(z, ONE), (ONE, z)])


def _belongs(k, c, pairs):
    return any(gauss_divmod_nearest(sub(mul(v, k), d), c)[1] == ZERO for d, v in pairs)


def _transducer():
    """Compute each generator increment from a representative of its prefix."""
    reps, _ = bk.build_gaussian_schreier_generators()
    states = {p: j for j, p in enumerate(reps)}
    assert len(states) == 384 and states[bk.G_I] == 0
    slopes = np.zeros((384, 2), dtype=np.int64)
    turns = np.zeros(384, dtype=np.int64)
    transitions = np.zeros((384, 8), dtype=np.int64)
    classes = Counter()
    for p, lift in reps.items():
        w = bk.eval_w_scz_gaussian_128(lift)

        def difference(generator):
            v = bk.eval_w_scz_gaussian_128(bk.gmat_mul(lift, generator))
            z, t = sub(v, w)
            assert t == 0 and z % 32 == 0
            return z // 32

        j = states[p]
        turns[j] = difference(bk.G_S)
        assert abs(turns[j]) <= 1
        assert difference(((I, ZERO), (ZERO, (0, -1)))) == 0
        a, b = slopes[j] = (difference(bk.G_T1), difference(bk.G_TI))
        u, v = p[0][0], p[1][0]
        even = [z for z in (u, v) if norm(z) % 2 == 0]
        if not even or even == [ZERO]:
            assert (a, b) == (0, 0)
        elif norm(even[0]) % 4 == 2:
            assert abs(a) == abs(b) == 1
        else:
            assert a == 0 and abs(b) == 2
        classes[int(a*a + b*b)] += 1
        for x in range(4):
            for y in range(2):
                q = x, y
                tq = ((ONE, q), (ZERO, ONE))
                assert difference(tq) == a*x + b*y
                after_t = bk.gmat_mod8(bk.gmat_mul(p, tq))
                transitions[j, x+4*y] = states[after_t]
    after_s = np.array([states[bk.gmat_mod8(bk.gmat_mul(p, bk.G_S))] for p in reps])
    # A turn between two active translation slopes costs zero.
    active = np.any(slopes != 0, axis=1)
    assert np.all(turns[active & active[after_s]] == 0)
    return slopes, turns, transitions, after_s, {str(k): v for k, v in sorted(classes.items())}


def _divide(x, y):
    q, remainder = gauss_divmod_nearest(x, y)
    assert remainder == ZERO
    return q


def _inverse(x, c):
    g, v, _ = gauss_egcd(x, c)
    assert norm(g) == 1
    return mul(v, conj(g))


def _short_formula(v, c):
    """The four values 4*K(d/v,c) for d = 1, -1, i, -i."""
    r, s = c
    e = 2*((s//2) % 2)
    h = e * (-1 if ((r-s-1)//4) % 2 else 1)
    if v == ONE:
        return 0, 2*s, r-s-1, 1-r-s
    if v == (1, 1):
        return s+e, -s+e, s-e, -s-e
    assert v == (2, 0)
    return -s+h, s+h, 1-r-h, r-1-h


def _reps(d, v):
    """Primary c modulo (2+2i)vd, coprime to vd, for small products."""
    vd = mul(v, d)
    if norm(vd) == 5:
        candidates = [add(ONE, mul(LEVEL, (k, 0))) for k in range(5)]
    else:
        candidates = [ONE, (-1, 2), (3, 2), (1, 4)][:norm(vd)]
    reps = [c for c in candidates if norm(gauss_egcd(c, vd)[0]) == 1]
    assert len(reps) == (4 if norm(vd) == 5 else norm(vd))
    for j, c in enumerate(reps):
        assert gauss_canon8(c) == ONE
        assert all(gauss_divmod_nearest(sub(c, b), mul(LEVEL, vd))[1] != ZERO
                   for b in reps[:j])
    return reps


def _affine_checks(slopes):
    """Recover intercepts and slopes of every small-product progression."""
    reps, _ = bk.build_gaussian_schreier_generators()
    by_column = {}
    for p, slope in zip(reps, slopes, strict=True):
        key = (p[0][0], p[1][0])
        value = tuple(map(int, slope))
        assert by_column.setdefault(key, value) == value
    five = [(a, b) for a in range(-2, 3) for b in range(-2, 3) if a*a + b*b == 5]
    pairs = (list(TWELVE)
             + [(d, ONE) for d in five]
             + [(d, v) for v in [(1, 2), (1, -2)] for d in UNITS])
    counts = Counter()
    max_intercept = 0
    sharp_rows = []
    for d, v in pairs:
        step = mul(LEVEL, mul(v, d))
        for c in _reps(d, v):
            counts[norm(mul(v, d))] += 1
            u = mul(sub(v, d), _inverse(c, mul(LEVEL, v)))
            A = _divide(add(mul(u, c), d), v)
            assert gauss_canon8(A) == ONE
            assert norm(gauss_egcd(A, c)[0]) == 1
            slope = by_column[gauss_canon8(u), gauss_canon8(v)]
            base = 4*bk.eval_k_plus_cocycle(A, c)[0]
            vals = []
            for q in (ZERO, ONE, I):
                C = add(c, mul(step, q))
                B = _divide(add(mul(u, C), d), v)
                t = mul(LEVEL, q)
                four_k = base - slope[0]*t[0] - slope[1]*t[1]
                assert four_k == 4*bk.eval_k_plus_cocycle(B, C)[0]
                if v in SMALL and d in UNITS:
                    assert four_k == _short_formula(v, C)[UNITS.index(d)]
                vals.append(four_k)
            if norm(mul(v, d)) == 5:
                # 4*K = base + (x,y) dot (q.real,q.imag) for c+step*q.
                x, y = vals[1]-base, vals[2]-base
                assert 5*(x*x+y*y) <= 4*norm(step)
                h, k = mul(c, conj(step))
                error = abs(base*norm(step) - h*x - k*y)
                assert error <= 4*norm(step)
                if slope[0]**2 + slope[1]**2 == 4:
                    assert 5*error <= 16*norm(step)
                assert (5*error) % norm(step) == 0
                max_intercept = max(max_intercept, 5*error//norm(step))

                # In coordinates centered at 1, 20*K = a*(r-1) + b*s + h0.
                # The step has norm 40, so the change of coordinates divides by 8.
                a, b = _divide(mul((x, y), step), (8, 0))
                h0 = 5*base - a*(c[0]-1) - b*c[1]
                assert (abs(a), abs(b)) in {(4, 2), (3, 1), (1, 3), (0, 0)}
                assert (abs(a) == 4) == ((d, v) in SHARP)
                if (d, v) in SHARP:
                    assert (a, b) == (2*mul(d, v)[1], -2)
                assert abs(h0) <= (16 if (a, b) != ZERO else 20)
                if abs(a) == 4 and abs(h0) == 16:
                    sharp_rows.append((d, v, c, a, b, h0))
    expected_rows = []
    for d, v in SHARP:
        if mul(d, v) == (1, 2):
            expected_rows.append((d, v, (3, 2), 4, -2, 16))
        else:
            expected_rows.append((d, v, (5, 4), -4, -2, -16))
    assert sorted(sharp_rows) == sorted(expected_rows)
    return {"progressions_by_norm": {str(k): v for k, v in sorted(counts.items())},
            "norm5_relative_equality_rows": len(sharp_rows),
            "norm5_max_intercept_times_20": max_intercept}


def _norm9_bases():
    """Bound the eight norm-nine relations at the eight primary bases modulo 3L."""
    bases = [ONE, (-1, 2), (-1, -2), (3, 2), (3, -2), (1, 4), (1, -4), (5, 0)]
    assert {(r % 3, s % 3) for r, s in bases} == {
        (x, y) for x in range(3) for y in range(3) if (x, y) != ZERO
    }
    for c in bases:
        assert gauss_canon8(c) == ONE and norm(c) <= 25
        for u in UNITS:
            for k in (mul(u, (3, 0)), mul(u, _inverse((3, 0), c))):
                assert abs(bk.eval_k_plus_cocycle(k, c)[0]) <= 1


def _small_census(slopes, turns, transitions, after_s, cutoff):
    """Enumerate classes by rectangular Hermite representatives and integer division."""
    moduli = classes = ties = 0
    exceptional = []
    outside_s5 = []
    sharp_counts = {}
    directional_ties = 0
    for r in range(1-cutoff, cutoff, 2):
        for s in range(-cutoff, cutoff, 2):
            c = r, s
            n = norm(c)
            if (r-s-1) % 4 or n <= 1 or n >= cutoff**2:
                continue
            moduli += 1
            g = gcd(r, s)
            indices = np.arange(n, dtype=np.int64)
            a, b = indices//g, indices % g
            # Lift k to A=k+(1-k)c. All intermediate integers fit in int64:
            # |A| < 2^19 and |c| < 64 at the first step, then both <=64.
            x, y = a + (1-a)*r + b*s, b + (1-a)*s - b*r
            z, t = np.full(n, r, np.int64), np.full(n, s, np.int64)
            prefix = np.zeros(n, dtype=np.int64)
            total = np.zeros(n, dtype=np.int64)
            for _ in range(n.bit_length()):
                den = z*z+t*t
                active = den > 0
                if not active.any():
                    break
                safe = np.maximum(den, 1)
                q = (2*(x*z+y*t)+den)//(2*safe)
                h = (2*(y*z-x*t)+den)//(2*safe)
                after_t = transitions[prefix, ((q-(h & 2)) % 4) + 4*(h % 2)]
                cost = slopes[prefix, 0]*q + slopes[prefix, 1]*h + turns[after_t]
                total += np.where(active, cost, 0)
                prefix = after_s[after_t]
                x, y, z, t = (np.where(active, z, x), np.where(active, t, y),
                              q*z-h*t-x*active, q*t+h*z-y*active)
                assert np.all(2*(z*z+t*t) <= den)
            assert not (z*z+t*t).any()
            coprime = x*x+y*y == 1
            classes += int(coprime.sum())
            assert np.all(total[coprime] % 4 == 0)
            m = max(2*abs(s), abs(r-1)+abs(s))
            assert np.max(np.abs(total[coprime])) == m
            equal = np.flatnonzero(coprime & (np.abs(total) == m))
            ties += len(equal)
            # Off the twelve short classes check |K| < |c|/(2√5) + 4/5.
            excess = 5*np.abs(total) - 16
            large = np.flatnonzero(coprime & (excess >= 0) & (excess**2 >= 20*n))
            for j in large:
                k = int(a[j]), int(b[j])
                assert _belongs(k, c, TWELVE)
            # total = 4*K and m = 4*M. Check both inequalities outside S5
            # and require all four predicted relative equality classes.
            envelope = max(4*abs(r-1)+2*abs(s), 5*abs(s))
            assert envelope <= 4*m
            sharp = 0
            for j in np.flatnonzero(coprime & (5*np.abs(total) >= envelope + 16)):
                k = int(a[j]), int(b[j])
                if _belongs(k, c, S5):
                    continue
                assert 5*abs(int(total[j])) == envelope + 16
                directional_ties += 1
                if envelope < 4*m:
                    continue
                assert s == 0 and r > 1 and r % 20 == 17 and _belongs(k, c, SHARP)
                sharp += 1
            assert sharp == (4 if s == 0 and r > 1 and r % 20 == 17 else 0)
            if sharp:
                sharp_counts[str(r)] = sharp
            for j in equal:
                k = int(a[j]), int(b[j])
                if not _belongs(k, c, S5):
                    row = [r, s, *k, int(total[j])//4]
                    outside_s5.append(row)
                    if not _belongs(k, c, TWELVE):
                        exceptional.append(row)
    return {"norm_strictly_below": cutoff**2, "moduli": moduli, "classes": classes,
            "directional_equalities": directional_ties,
            "relative_equalities_by_modulus": sharp_counts, "outside_s5": outside_s5,
            "maximizing_classes": ties, "outside_short_families": exceptional}


def certify_gaussian_envelope():
    """Verify all finite inputs of the global piecewise Gaussian maximum."""
    if not __debug__:
        raise RuntimeError("Run without -O for the exact Gaussian checks")
    slopes, turns, transitions, after_s, classes = _transducer()
    _norm9_bases()
    return {
        "states_by_squared_slope": classes,
        "affine": _affine_checks(slopes),
        "census": _small_census(slopes, turns, transitions, after_s, 64),
    }
