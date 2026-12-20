"""An integer right-inverse certificate for two elliptic gamma Jacobians.

Run python3 -BO verify_rank_six.py with python-flint 0.9.0, NumPy, SciPy
and g++ (C++17 with __int128). LAPACK only proposes a dyadic matrix.
"""
import argparse
import ctypes as ct
from itertools import combinations
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

os.environ.setdefault("OMP_NUM_THREADS", "4")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "4")

from flint import arb, ctx
import numpy as np
from scipy.linalg import inv

from orbit45 import tables
from verify_cyclic_trace import require

D = 1 << 35
U = 1 << 56


def patterns():
    """Sort pairs by a fixed arithmetic permutation key and break ties lexically."""
    rows = [s for s in combinations(range(19), 6) if sum(s) % 19 == 0]
    groups = [[] for _ in range(19)]
    for s in rows:
        groups[sum(i*i for i in s) % 19].append(s)

    def key(pair):
        v = 1
        for i in pair:
            v = v*19+i
        return (v**3 + 83*v**2 - 23*v) % 1000000007, pair

    pairs = [a+b for g in groups for a in g for b in g if set(a).isdisjoint(b)]
    require(len(pairs) == 6678, "admissible pairs")
    return np.array(sorted(pairs, key=key), dtype=np.int64)


def convert(n):
    rows, old = tables(n)
    kept = [i for i in range(len(rows)) if i not in old]
    cols = {k: i+1 for i, k in enumerate(kept)}
    size = len(cols)
    require(size == {4: 322, 5: 3306}[n], "dimensions")
    coeff = np.empty((2, 19, size, 2), dtype=np.int64)
    indices = np.zeros((19, size), dtype=np.int64)

    def rounded(x):
        y = U*x
        v = int((y.mid()+arb(1)/2).floor().unique_fmpz())
        require(abs(y-v) < 1 and abs(v) < 2**62, "input enclosure")
        return v

    for j, k in enumerate(kept):
        ratios, idx = rows[k]
        for t in range(19):
            if t:
                c = idx[t]
                indices[t, j] = (1 if c > 0 else -1)*cols[abs(c)-1]
            for d, z in enumerate([ratios[t], 1/ratios[t]]):
                coeff[d, t, j] = rounded(z.real), rounded(z.imag)
    for t in range(1, 19):
        require(sorted(abs(indices[t])) == list(range(1, size+1)), "action")
    return size, coeff, indices


def compile_check(path, backend="cpu"):
    src = Path(__file__).with_name("rank_six.cpp")
    lib = Path(path)/"rank_six.so"
    compile_cpp = ["g++", "-std=c++17", "-O3", "-fPIC", "-fopenmp", str(src)]
    if backend == "cpu":
        subprocess.run(compile_cpp+["-shared", "-o", str(lib)], check=True)
    else:
        require(backend in ("cuda", "compare"), "unknown backend")
        obj = Path(path)/"rank_six.o"
        compile_cpp.append("-DCUDA_RESIDUAL")
        if backend == "compare":
            compile_cpp.append("-DCOMPARE_CUDA")
        subprocess.run(compile_cpp+["-c", "-o", str(obj)], check=True)
        subprocess.run(["nvcc", "-std=c++17", "-O3", "-arch=sm_80", "-shared",
                        "-Xcompiler", "-fPIC,-fopenmp", str(src.with_name("rank_six_cuda.cu")),
                        str(obj), "-lcublas", "-o", str(lib)], check=True)
    f = ct.CDLL(str(lib))
    array = np.ctypeslib.ndpointer(dtype=np.int64, flags="C_CONTIGUOUS")
    f.build.argtypes = [ct.c_int, array, array, array, array]
    f.build.restype = ct.c_int64
    f.verify.argtypes = [ct.c_int, array, array, ct.c_int64, array]
    f.verify.restype = ct.c_int
    return f


def run(n, pairs, f):
    size, coeff, indices = convert(n)
    mat = np.empty((size, size, 2), dtype=np.int64)
    error = f.build(size, pairs[:size], coeff, indices, mat)
    print("Period", n, "size", size, "error numerator", error, flush=True)
    # This proposal can be arbitrary. The C++ routine checks it by exact
    # complex integer multiplication, so LAPACK need not be trusted.
    x = (mat[:, :, 0]+1j*mat[:, :, 1])/D
    v = inv(x, overwrite_a=True)
    del x
    require(np.max(np.abs(v)) < 2**18, "proposal")
    bt = np.empty_like(mat)
    bt[:, :, 0] = np.rint(D*v.real.T)
    bt[:, :, 1] = np.rint(D*v.imag.T)
    del v
    report = np.zeros(3, dtype=np.int64)
    require(f.verify(size, mat, bt, error, report) == 1, "inverse verification")
    limits = {4: (4500, 3600, 10000, 1000), 5: (113000, 65000, 100000, 4)}
    tolerance, norm, residual, factor = limits[n]
    require(error <= tolerance and report[0] <= norm and report[1] < residual
            and factor*int(report[2]) < D, "published bounds")
    print("PASS norm bound", report[0], "center residual and total bound times", D,
          report[1], report[2], flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--backend", choices=("cpu", "cuda", "compare"), default="cpu",
                        help="compute exact residuals on CPU, CUDA, or both with row comparison")
    args = parser.parse_args()
    with TemporaryDirectory() as path, ctx.workprec(128):
        f = compile_check(path, args.backend)
        pairs = patterns()
        ctx.threads = 4
        for n in (4, 5):
            run(n, pairs, f)
            if args.backend == "compare":
                print("PASS CPU and CUDA agree on every exact residual row sum")


if __name__ == "__main__":
    main()
