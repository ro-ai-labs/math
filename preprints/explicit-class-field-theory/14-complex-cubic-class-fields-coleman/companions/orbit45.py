"""Rigorous gamma ratios and signed orbit indices for periods four and five.

Run with Python 3 and python-flint 0.9.0. Period three provides a check
against a direct open-strip series using the original cyclic coordinates.
"""
from collections import defaultdict
from math import ceil, log, prod

from flint import acb, acb_mat, acb_poly, arb, ctx

from verify_cyclic_trace import e, gamma_table, orbit, require
from verify_sextic_cones import C, I, L, X, add, det, mm, mv

BETA = ((-13, 3, -1), (-57, 13, -4), (-19, 4, 0))
PARAMS = {
    # norm, N times the coordinates of T/C_n, beta, lambda, #orbits
    3: (109, (-7, -19, -2), 26, 45, 36),
    4: (1295, (26, 108, 129), 642, 993, 325),
    5: (16531, (-246, -655, 859), 6584, 11355, 3306),
}
Q = 19
J = range(Q)
BLOCK = 64


def orbits(n):
    N, w, beta, lam, num = PARAMS[n]
    # The matrix C has columns 19,19T,19S in the power basis of beta.
    require(mm(C, BETA) == mm(X, C), "beta in the period basis")
    require(mm(C, L) == mm(add(add(mm(X, X), X), I, -3), C), "lambda")
    mat = I
    for _ in range(1, n):
        mat = add(mm(mat, L), I)
    require(det(mat) == N and mv(mat, w) == (0, N, 0), "cyclic generator")
    for mat, residue in ((L, lam), (BETA, beta)):
        require(all((x-residue*y) % N == 0 for x, y in zip(mv(mat, w), w)), "action")
    require(pow(beta, -9, N) == lam and pow(lam, n, N) == 1, "periods")
    points = [tuple(k*a % N for a in w) for k in range(N)]
    require(len(set(points)) == N and all(t*s for x, t, s in points[1:]),
            "distinct shifts and no walls")
    ids = {0: -1}
    reps = []
    old = set()
    for k in range(1, N):
        if k not in ids:
            row = len(reps)
            reps.append(k)
            orb = {k*lam**i % N for i in range(n)}
            if len(orb) != n:
                require(n == 4 and len(orb) == 2, "short orbit")
                old.add(row)
            for h in orb:
                ids[h] = row
    require(len(reps) == num and len(old) == (3 if n == 4 else 0), "number of orbits")
    shifts = {sign*6**j % Q: (sign, sign*pow(beta, -j, N))
              for sign in (-1, 1) for j in range(9)}
    require(len(shifts) == 18, "quadratic labels")
    indices = []
    for k in reps:
        idx = [0]*Q
        for t, (sign, scale) in shifts.items():
            idx[t] = sign*(1+ids[k*scale % N])
        indices.append(idx)
    return points, ids, reps, indices, old


def powers(a, n):
    """1,a,...,a^(n-1), with logarithmic depth to control interval growth."""
    v = [acb(1)]
    while len(v) < n:
        step = a if len(v) == 1 else v[len(v)//2]**2
        v.extend([z*step for z in v[:n-len(v)]])
    return v


def coefficients(q, p, count):
    # The columns of the matrix are indexed by (block number, residue).
    out = [[] for _ in range(BLOCK)]
    step = Q*BLOCK
    a, b = powers(q, step+1), powers(p, step+1)
    blocks = zip(powers(q**step, count), powers(p**step, count))
    for j, (z, w) in enumerate(blocks):
        for i in range(BLOCK):
            for r in range(Q):
                h = i*Q+r+1
                d = j*step+h
                out[i].append(1/(d*(1-z*a[h])*(1-w*b[h])))
    return out


def gamma_sums(n, points, ids, reps, old, T, S, tol):
    N = len(points)
    q, p = e(T), e(S)
    require(abs(q) < 1 and abs(p) < 1, "periods")
    bound = (1-abs(q))*(1-abs(p))
    groups = defaultdict(list)
    step = Q*BLOCK
    for k in range(1, N):
        x, t, s = points[k]
        a = e((x+t*T+s*S)/N)
        rho = abs(a).upper()
        require(0 < rho < 1, "open strip")
        # A floating-point estimate proposes a number of blocks. The tail
        # of every shifted series is then verified by interval arithmetic.
        size = ceil((float(tol.log())-12)/(step*log(float(rho))))
        # Share the same coefficient matrix for nearby long series.
        stride = 1 << max(size.bit_length()-3, 0)
        size = (size+stride-1)//stride*stride
        M = step*size
        tail = rho**(M+1)/((M+1)*(1-rho)*bound)
        require(tail < tol, ("tail", k, M, tail))
        groups[size].append((k, a))
    c = coefficients(q, p, max(groups))
    sums = [[acb(0) for _ in J] for _ in reps]
    for size, group in groups.items():
        block = acb_mat([line[:size*Q] for line in c])
        for start in range(0, len(group), 256):
            chunk = group[start:start+256]
            rows = acb_mat([powers(a**Q, BLOCK) for k, a in chunk])*block
            for i, (k, a) in enumerate(chunk):
                row = sums[ids[k]]
                # d = (19*BLOCK)*j + 19*l + r + 1
                high = powers(a**step, size)
                low = powers(a, Q+1)
                for r in J:
                    b = rows[i, r]
                    for j in range(1, size):
                        b += rows[i, j*Q+r]*high[j]
                    row[(r+1) % Q] += b*low[r+1]
    result = []
    for i, row in enumerate(sums):
        # The forward DFT uses a negative exponent. Reverse indices so
        # the argument of F gains t/19 rather than losing it.
        freq = acb.dft(row)
        factor = n//2 if i in old else 1
        result.append([factor*freq[-t] for t in J])
    return result


def tables(n):
    """Return one pair (ratios, signed one-based indices) per nonzero orbit.

    Each ratio is R(y,t)=V_n(y+t/19)/V_n(y); the accompanying integer
    describes its variable modulo nineteenth roots of unity. A negative
    index means an inverse, 0 denotes the constant 1. The second return
    value lists the zero-based rows of old orbits.
    """
    points, ids, reps, indices, old = orbits(n)
    N = len(points)
    digits = max(26, ctx.prec-32)
    tol = arb(2)**(-digits)
    with ctx.extraprec(48):
        roots = acb_poly([-1, 12, 7, 1]).roots(tol=tol*2**(-50), maxprec=ctx.prec*2)
        lam, = [v for v in roots if v.imag > 0]
        T = (lam-1)/Q
        S = T/lam
        F = gamma_sums(n, points, ids, reps, old, T, S, tol)
        err = arb(0, (4*n*tol).upper())
        pad = acb(err, err)
        result = []
        for i, k in enumerate(reps):
            a, b = F[i], F[ids[N-k]]
            # The reflected point T+S-u corresponds to -k and -t.
            row = [acb(1)]+[(a[t]-b[-t]-a[0]+b[0]+pad).exp() for t in range(1, Q)]
            require(all(z.is_finite() and abs(z) > 0 for z in row), "finite ratios")
            result.append((row, indices[i]))
    return result, old


def check():
    for n in (3, 4, 5):
        rows, old = tables(n)
        if n == 3:
            pts, _, reps, _, _ = orbits(3)
            roots = acb_poly([-1, 12, 7, 1]).roots(tol=arb("1e-30"))
            lam, = [v for v in roots if v.imag > 0]
            T = (lam-1)/Q
            gamma = gamma_table(T, T/lam, [e(arb(j)/Q) for j in J])
            for k, (raw, _) in zip(reps, rows):
                for j in J:
                    val = prod(gamma[h][j]/gamma[h][0] for h in orbit(pts[k][0]))
                    require(val.overlaps(raw[j]), ("direct series", k, j))
            print("PASS 684 ratios compared to the period-three series")
        for raw, indices in rows:
            require(all(z.rel_accuracy_bits() >= 80 for z in raw), "precision")
            for j in range(1, Q):
                index = indices[j]
                base = rows[abs(index)-1][0][1]
                quotient = raw[j]/base if index > 0 else raw[j]*base
                require((quotient**Q).contains(1), ("phase", j, index))
        print("PASS", n, "orbits", len(rows), "short", len(old), "and transport")


if __name__ == "__main__":
    with ctx.workprec(128):
        check()
