"""Verify the period-six affine orbit matrices and every local Jacobian.

Run python3 -BO verify_affine6.py. Requires python-flint, NumPy, SciPy and
g++ with C++20, OpenMP and __int128. Only the integer tests accept a proposal.
"""
from collections import Counter, defaultdict
import ctypes as ct
from itertools import combinations_with_replacement
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

os.environ.setdefault("OMP_NUM_THREADS", "4")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "4")

from flint import arb, ctx
import numpy as np
from scipy.linalg import inv, solve

from orbit45 import tables
from verify_cyclic_trace import e, require

from formula_orbit import block_counts, period_counts

PERIOD = 6
SIZES = {h: count for (k, h), count in block_counts(PERIOD).items() if k == PERIOD}
N = sum(SIZES.values())
M = sum(h*c for h, c in SIZES.items())
EXTRA = 50  # redundant columns for the rank test
# The fixed-width C++ implementation and its overflow proof specialize to this layout.
require((N, M, EXTRA) == (1931, 34443, 50), "certified C++ dimensions")
H = N+EXTRA


def patterns():
    """Balanced mass-five tables modulo signed dilation, in a fixed order."""
    rows = defaultdict(list)
    for t in combinations_with_replacement(range(19), 5):
        if sum(t) % 19 == 0:
            rows[sum(i*i for i in t) % 19].append(t)

    def orbit(a, b):
        for k in range(1, 19):
            u = tuple(sorted(t*k % 19 for t in a))
            v = tuple(sorted(t*k % 19 for t in b))
            yield u+v if pow(k, 9, 19) == 1 else v+u

    def key(t):
        v = 1
        for i in t:
            v = v*19+i
        return (v**3+83*v**2-23*v) % 1000000007, t

    reps = [a+b for g in rows.values() for a in g for b in g
            if set(a).isdisjoint(b) and a+b == min(orbit(a, b))]
    require(len(reps) == 3190, "table count")
    return np.array(sorted(reps, key=key)[:H], dtype=np.int32)


def group_rows(rows, old):
    """Sort by first appearance of the H-orbit, then in original order."""
    seen, order, pos = set(), [], [0]
    for i, (_, ix) in enumerate(rows):
        if i in old or i in seen:
            continue
        group = {abs(t)-1 for t in ix if t}
        require(i in group and group.isdisjoint(seen) and group.isdisjoint(old), "orbit partition")
        for j in group:
            require({abs(t)-1 for t in rows[j][1] if t} == group, "multiplier action")
        order.extend(sorted(group))
        seen.update(group)
        pos.append(len(order))
    cycles = sum(period_counts(PERIOD).values())
    require(len(order) == M and len(rows) == cycles and len(old) == cycles-M, "long orbits")
    require(Counter(b-a for a, b in zip(pos, pos[1:])) == SIZES,
            "local sizes")
    return order, np.array(pos, dtype=np.int32)


def analytic():
    rows, old = tables(PERIOD)
    order, pos = group_rows(rows, old)
    columns = {j: i+1 for i, j in enumerate(order)}
    ix = np.zeros((M, 19), dtype=np.int32)
    raw = np.empty((M, 2, 19, 2, 2), dtype=np.int64)
    phases = [e(arb((-13*PERIOD*t**3) % 19)/19) for t in range(19)]

    def words(x):
        y = x*(1 << 64)
        v = int((y.mid()+arb(1)/2).floor().unique_fmpz())
        require(abs(y-v) < 1 and abs(v) < 2**72, "input enclosure")
        lo = v % (1 << 64)
        return lo if lo < 2**63 else lo-2**64, v >> 64

    for j, k in enumerate(order):
        ratios, idx = rows[k]
        for t in range(19):
            if t:
                c = idx[t]
                ix[j, t] = (1 if c > 0 else -1)*columns[abs(c)-1]
            z = phases[t]*ratios[t]
            for d, v in enumerate((z, 1/z)):
                raw[j, d, t] = words(v.real), words(v.imag)
    for t in range(1, 19):
        require(sorted(abs(ix[:, t])) == list(range(1, M+1)), "signed permutation")
    print("PASS 34443 long orbits in 1931 groups", flush=True)
    return pos, ix, raw


def compile_check(path):
    src = Path(__file__).with_name("matrix6.cpp")
    lib = Path(path)/"matrix6.so"
    subprocess.run(["g++", "-std=c++20", "-O3", "-fopenmp", "-fPIC", "-shared",
                    str(src), "-o", str(lib)], check=True)
    f = ct.CDLL(str(lib))
    i32 = np.ctypeslib.ndpointer(dtype=np.int32, flags="C_CONTIGUOUS")
    i64 = np.ctypeslib.ndpointer(dtype=np.int64, flags="C_CONTIGUOUS")
    f.build.argtypes = [i32, i32, i64, i32, i64, i64, i64, i64]
    f.build.restype = None
    f.left.argtypes = [i64]*3
    f.left.restype = ct.c_int64
    f.solve_bound.argtypes = [i64]*5
    f.solve_bound.restype = ct.c_int64
    f.schur.argtypes = [i64]*3
    f.schur.restype = None
    f.local.argtypes = [i32]+[i64]*6
    f.local.restype = ct.c_int64
    return f


def unpack(x, bits):
    return (x[..., 0]+1j*x[..., 1])/(1 << bits)


def trial(x, bits):
    a = x*(1 << bits)
    require(np.max(abs(a)) < 2**62, "bounded proposal")
    return np.rint(np.stack([a.real, a.imag], axis=-1)).astype(np.int64, order="C")


def verify(f):
    pos, ix, raw = analytic()
    p = np.empty((N, N, 2), dtype=np.int64)
    q = np.empty((N, H, 2), dtype=np.int64)
    diff = np.empty((M, H, 2), dtype=np.int64)
    errors = np.empty(2*N+M, dtype=np.int64)
    f.build(pos, ix, raw, patterns(), p, q, diff, errors)
    require(0 <= errors.min() and errors.max() <= 110000, "row errors")
    print("PASS packed row errors in units of 2^-60", errors.max(), flush=True)

    # Check I-VA for the two square matrices. The right operand of
    # every C++ dot product is supplied transposed.
    for i, x in enumerate((p, q)):
        u = unpack(x, 60)
        v = trial(inv(u[:, :N]), 42)
        at = x[:, :N].transpose(1, 0, 2).copy()
        bound = f.left(v, at, errors[i*N:(i+1)*N])
        require(0 <= bound < 1 << 38, "left inverse residual")
        print("PASS", ("P", "Q0")[i], "left residual in units of 2^-60", bound, flush=True)

    # v and u refer to Q0 and Q. Bound the exact T row by row.
    tt = trial(solve(u[:, :N], u[:, N:]).T, 48)
    err = np.empty(N, dtype=np.int64)
    bound = f.solve_bound(v, q, errors[N:2*N], tt, err)
    require(0 <= err.min() and err.max() <= bound < 1 << 45, "transfer enclosure")
    print("PASS T error in units of 2^-60", bound, flush=True)
    y = np.empty((M, EXTRA, 2), dtype=np.int64)
    f.schur(diff, tt, y)
    a = unpack(y, 40)
    kt = np.empty_like(y)
    for size in sorted(SIZES):
        groups = np.array([list(range(i, j)) for i, j in zip(pos, pos[1:]) if j-i == size])
        pinv = np.linalg.pinv(a[groups])
        kt[groups] = trial(pinv.transpose(0, 2, 1), 36)
    bound = f.local(pos, diff, errors[2*N:], tt, err, y, kt)
    require(0 <= bound < 1 << 50, "local right inverse residual")
    print("PASS all 1931 local Jacobians, residual in units of 2^-52", bound)


if __name__ == "__main__":
    with TemporaryDirectory() as path, ctx.workprec(128):
        ctx.threads = 4
        verify(compile_check(path))
