"""Verify the additional rank hypotheses of the period-six permutation theorem.

Run python3 -BO verify_perm6.py after verify_affine6.py. The only required
input shared with that verifier is its certified analytic construction.
"""
from collections import defaultdict
import ctypes as ct
from itertools import combinations_with_replacement
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from verify_affine6 import analytic, ctx, inv, M, N, SIZES, np, require, trial, unpack
from count_patterns import count_patterns, completion_window
from flint import acb, arb

# Counts follow from signed dilation and the period matrices. The fixed
# layout below is also checked against the 128-bit bounds in perm6.cpp.
pattern_counts = count_patterns(19, 4).centered
m = sum(pattern_counts[1:])
even = sum(num for size, num in SIZES.items() if size % 2 == 0)
r = N+even-m
require(completion_window(SIZES)[0] <= m and (m, r, even) == (3786, 41, 1896),
        "certified C++ dimensions")


def patterns(r):
    groups = defaultdict(list)
    for tup in combinations_with_replacement(range(19), r):
        if sum(tup) % 19 == 0:
            groups[sum(i*i for i in tup) % 19].append(tup)
    pad = (19,)*(4-r)
    for group in groups.values():
        for a in group:
            for b in group:
                if set(a).isdisjoint(b):
                    yield a+pad+b+pad


def compile_check(path):
    src = Path(__file__).with_name("perm6.cpp")
    lib = Path(path)/"perm.so"
    subprocess.run(["g++", "-std=c++20", "-O3", "-fopenmp", "-fPIC", "-shared",
                    str(src), "-o", str(lib)], check=True)
    f = ct.CDLL(str(lib))
    i32 = np.ctypeslib.ndpointer(dtype=np.int32, flags="C_CONTIGUOUS")
    i64 = np.ctypeslib.ndpointer(dtype=np.int64, flags="C_CONTIGUOUS")
    f.perm_eval.argtypes = [i32, i32, i64, i32, i32]+[i64]*5
    f.perm_kernel.argtypes = [i64]*4
    f.perm_compress.argtypes = [i32]+[i64]*4
    f.perm_checks.argtypes = [i32]+[i64]*7
    f.perm_eval.restype = f.perm_compress.restype = f.perm_checks.restype = None
    f.perm_kernel.restype = ct.c_int64
    return f


def proposals(v):
    """Propose a left inverse and left nullspace matrix for v."""
    ix = np.arange(m+r)
    np.random.default_rng(42).shuffle(ix)
    a = v[ix].T
    b = inv(a[:, :m])
    l = np.vstack([-b@a[:, m:], np.eye(r)])[np.argsort(ix)]
    y = np.linalg.qr(l)[0]
    z = np.vstack([b, np.zeros((r, m))])[np.argsort(ix)]
    z -= y@(y.conj().T@z)
    for _ in range(3):
        y -= z@(v.T@y)
    return trial(z.T, 46), trial(y.T, 60)


def pinv(x, bits):
    return trial(np.swapaxes(np.linalg.pinv(unpack(x, bits)), -1, -2), 43)


def separate(u):
    def entry(a):
        y = int(a[0]) % (1 << 64)+(int(a[1]) << 64)
        return arb(y, 1)/(1 << 64)
    vals = [(acb(entry(x), entry(y))**19).real for x, y in u[:, 0, 1]]
    vals.sort(key=lambda t: t.mid())
    require(all(a < b for a, b in zip(vals, vals[1:])), "real separation")
    print("PASS 34443 distinct nineteenth powers in column 1", flush=True)


def separate6(raw):
    if raw.shape != (34443, 2, 19, 2, 2):
        raise ValueError("unexpected period-six input shape")

    def signed(words):
        lo, hi = words
        return (int(hi) << 64) + (int(lo) % (1 << 64))

    intervals = []
    for row in raw:
        for sign in range(2):
            x, y = map(signed, row[sign, 1])
            center = x*x + y*y
            radius = 2*(abs(x)+abs(y)+1)
            intervals.append((center-radius, center+radius))
    intervals.sort()
    gap = min(low - high for (_, high), (low, _) in zip(intervals, intervals[1:]))
    if gap <= 1 << (128-31):
        raise ArithmeticError("period-six separation failed")
    print("PASS 68886 squared moduli, gap > 2^-31", flush=True)


def verify(f):
    pos, ix, u = analytic()
    separate(u)
    separate6(u)
    from verify_763 import check763
    check763(u)
    p3, p4 = list(patterns(3)), list(patterns(4))
    require((len(p3), len(p4)) == tuple(pattern_counts[3:]), "table counts")
    require(p3[1] == (0, 0, 0, 19, 2, 3, 14, 19) and
            p3[20] == (4, 6, 9, 19, 2, 3, 14, 19), "diagonal tables")
    pat = np.array(p3+p4, np.int32)
    charged = np.array([[(b+c) % 19, (b-c) % 19, (b+d) % 19, (b-d) % 19]
                        for b in range(19) for c in range(10) for d in range(10)
                        if 2*(c*c-d*d) % 19 == 1], np.int32)
    require(charged.shape == (95, 4), "second moment")
    x, err, d, rows, rerr = [np.empty(t, np.int64) for t in
                             ((m+r, m, 2), m+r, (2, N, 2), (2*M, 95, 2), 2*M)]
    f.perm_eval(pos, ix, u, pat, charged, x, err, d, rows, rerr)
    print("PASS packed errors in units of 2^-60", err.max(), rerr.max(), flush=True)
    b, y = proposals(unpack(x, 60))
    ratio = f.perm_kernel(x.transpose(1, 0, 2).copy(), err, b, y)
    require(0 <= ratio <= 1 << 60, "kernel bound")
    print("PASS kernel bounds, fraction of threshold in units of 2^-60", ratio, flush=True)
    a, s = np.empty((3*r, N, 2), np.int64), np.empty((2*r, even, 2), np.int64)
    f.perm_compress(pos, y, d, a, s)
    rr = np.empty_like(rows)
    for lo, hi in zip(pos, pos[1:]):
        rr[2*lo:2*hi] = pinv(rows[2*lo:2*hi], 60)
    f.perm_checks(pos, a, s, rows, rerr, pinv(a, 50), pinv(s, 50), rr)
    print("PASS distinct first diagonal, ranks 123 and 82, all local ranks 18 or 36")


if __name__ == "__main__":
    with TemporaryDirectory() as path, ctx.workprec(128):
        ctx.threads = 4
        verify(compile_check(path))
