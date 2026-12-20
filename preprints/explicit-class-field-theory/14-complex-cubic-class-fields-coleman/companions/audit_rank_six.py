"""Cross-check selected rows of rank_six.cpp by differentiating in Acb.

python3 -BO audit_rank_six.py in the companion directory with the same
requirements as verify_rank_six.py. The module verify_many_traces
supplies a second unblocked gamma series for all period-four ratios.
"""
from math import prod
from tempfile import TemporaryDirectory
import numpy as np
from flint import acb, acb_poly, arb, ctx
from verify_cyclic_trace import require, e
from verify_rank_six import patterns, convert, compile_check, D
from orbit45 import tables


def indices(n):
    N, x, B = {4:(1295, 26, 642), 5:(16531, -246, 6584)}[n]
    lam = (B*B+B-3) % N
    require((B**3-B-1) % N == 0 and pow(B, -9, N) == lam, "beta")
    def orbit(y):
        return [y*pow(lam, -i, N) % N for i in range(n)]
    def reduced(y):
        return min(orbit(y))
    reps = sorted({reduced(k) for k in range(1, N)})
    full = [k for k in reps if len(set(orbit(k))) == n]
    loc = {k:i for i, k in enumerate(full)}
    # Differentiate wrt a fixed orbit h. The unique source orbit y of
    # R_n(y, t) carrying h is sign * beta^i h for t=sign*6^i.
    moves = {}
    for h in range(1, 19):
        (s, i), = [(sign, j) for sign in (-1, 1) for j in range(9)
                  if sign*6**j % 19 == h]
        moves[h] = s, [loc[reduced(s*B**i*k)] for k in full]
    rows, _ = tables(n)
    raw = [r for (r, _), k in zip(rows, reps) if k in loc]
    if n == 4:
        from verify_many_traces import gamma_rows
        b, = [v for v in acb_poly([-1, -1, 0, 1]).roots(tol=arb("1e-55")) if v.imag < 0]
        T = (b*b+b-4)/19
        gm = gamma_rows(N, lam, T, T/(19*T+1), [e(arb(i)/19) for i in range(19)])
        direct = [[prod(gm[h][t]/gm[h][0] for h in orbit(k*x)) for t in range(19)]
                  for k in full]
        require(all(a.overlaps(b) for R, S in zip(raw, direct) for a, b in zip(R, S)),
                "independent series")
        print("PASS independent series for",len(full)*19, "ratios")
        raw = direct
    return moves, raw


def differentiate(moves, raw, pair):
    n = len(raw)
    out = [acb(0) for _ in raw]
    for j in (0, 1):
        nums, dens = [(pair[k:k+6]+j)%19 for k in (0, 6)]
        weights = [(2*j-1)*prod(row[t] for t in nums)/prod(row[t] for t in dens)
                   for row in raw]
        for t in range(1, 19):
            mult = int(t in nums)-int(t in dens)
            if mult:
                sign, src = moves[t]
                for h, y in enumerate(src):
                    out[h] += sign*mult*weights[y]
    return out


def audit(n, f):
    pairs = patterns()
    size, coeff, ix = convert(n)
    matrix = np.empty((size, size, 2), dtype=np.int64)
    budget = f.build(size, pairs[:size], coeff, ix, matrix)
    print("Centered matrix", n, size, "error budget", budget)
    with ctx.workprec(210):
        moves, raw = indices(n)
        selected = range(size) if n == 4 else sorted({0, 1, size-1, *range(0, size, 103)})
        peak = arb(0)
        for i in selected:
            row = differentiate(moves, raw, pairs[i])
            # Infer power-of-two normalization from the actual row.
            m = max(abs(z.real)+abs(z.imag) for z in row)
            scale = 1
            while scale < m:
                scale *= 2
            require(scale > m and 2*m > scale, "row scale")
            error = sum(abs(z.real*D/scale-int(x))+abs(z.imag*D/scale-int(y))
                        for z, (x, y) in zip(row, matrix[i]))
            require(error < budget, (i, error, budget))
            peak = max(peak, error.upper())
        print("PASS checked",size*len(selected), "entries, rows",len(selected),
              "worst error numerator",peak.str(10), "budget",budget)


if __name__ == "__main__":
    with TemporaryDirectory() as path, ctx.workprec(128):
        ctx.threads = 4
        f = compile_check(path)
        for n in (4, 5):
            audit(n, f)
