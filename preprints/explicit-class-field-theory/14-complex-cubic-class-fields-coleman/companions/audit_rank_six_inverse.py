"""Cross-check inverse certificate with integer matrices from FLINT.

Run with python3 -BO audit_rank_six_inverse.py in the companion directory.
For larger period allow several GB of temporary storage in memory.
"""
from tempfile import TemporaryDirectory
import numpy as np
from flint import fmpz_mat, ctx
from scipy.linalg import inv
from verify_cyclic_trace import require
from verify_rank_six import patterns, convert, compile_check, D


def audit(n, f):
    m, coeff, ix = convert(n)
    matrix = np.empty((m, m, 2), dtype=np.int64)
    budget = f.build(m, patterns()[:m], coeff, ix, matrix)
    print("Centered matrix", n, m, "budget",budget, flush=True)
    b = inv((matrix[:,:,0]+1j*matrix[:,:,1])/D, overwrite_a=True)
    require(np.max(np.abs(b)) < 2**18, "proposal")
    r = np.rint(b.real*D).astype(np.int64)
    s = np.rint(b.imag*D).astype(np.int64)
    del b
    bound = max(sum(int(abs(a)+abs(c)) for a, c in zip(x, y)) for x, y in zip(r.tolist(), s.tolist()))
    R = fmpz_mat(r.tolist())
    S = fmpz_mat(s.tolist())
    del r, s
    X = fmpz_mat(matrix[:,:,0].tolist())
    Y = fmpz_mat(matrix[:,:,1].tolist())
    del matrix
    print("Integer matrices", n, "norm ceiling", (bound+D-1)//D, flush=True)
    Re = X*R-Y*S
    Im = Y*R+X*S
    del X, Y, R, S
    print("Integer product", n, flush=True)
    for j in range(m):
        Re[j, j] -= D*D
    worst = max(sum(abs(int(Re[j, k]))+abs(int(Im[j, k])) for k in range(m)) for j in range(m))
    total = worst + bound*budget
    require(total < D*D, "Neumann bound")
    print("PASS FLINT",n, "residual and total times D", (worst+D-1)//D, (total+D-1)//D, flush=True)


if __name__ == "__main__":
    with TemporaryDirectory() as path, ctx.workprec(128):
        ctx.threads = 8
        f = compile_check(path)
        for n in (4, 5):
            audit(n, f)
