"""Descent of the canonically normalized ratios at period six.

Run python3 -BO descend6.py. Requires python-flint and NumPy. The
auxiliary cyclotomic computations use only exact polynomial arithmetic.
"""
from functools import lru_cache
from itertools import product
from math import gcd, lcm, prod

import numpy as np
from flint import acb, acb_mat, arb, ctx, fmpz_poly as Poly, fmpq_poly as Rat

from orbit45 import powers
from orient6 import label, orbits, recover, POS, NEG
from phase6 import phase6, N, A, B, NW, PERIOD
from units4 import embedding
from verify_cyclic_trace import e, require

from formula_orbit import Q, RESIDUE, UNIT_POWER, divisors

SHIFTS = {s*pow(RESIDUE, i, Q) % Q: (s, s*pow(B, -i, N)) for i in range(UNIT_POWER) for s in (-1, 1)}
TABLES = [(POS, NEG), ((0, 1, 18), (2, 5, 12)), ((1, 2, 9), (5, 11, 15)),
          ((2, 3, 10), (6, 12, 16))]


def product_coordinates(m, unit=A, period=PERIOD):
    """Split off a largest cyclic factor, then choose a disjoint complement."""
    units = [k for k in range(1, m) if gcd(k, m) == 1]
    subgroup = {pow(unit, i, m) for i in range(period)}
    require(len(subgroup) == period, "full period")
    base = set(subgroup)
    generators = []
    exponent = lcm(*(p-1 for p in divisors(m) if len(divisors(p)) == 2))
    require(all(pow(k, exponent, m) == 1 for k in units), "residue exponent")
    while len(subgroup) < len(units):
        found = False
        for d in reversed(divisors(gcd(exponent, len(units)//len(subgroup)))):
            if d <= 1:
                break
            primes = [p for p in divisors(d) if len(divisors(p)) == 2]
            for k in units:
                if pow(k, d, m) in base and all(pow(k, d//p, m) not in subgroup for p in primes):
                    generators.append((k, d))
                    subgroup = {x*pow(k, i, m) % m for i in range(d) for x in subgroup}
                    found = True
                    break
            if found:
                break
        require(found, "cyclic direct factor")
    return generators


LEVELS = {m: product_coordinates(m) for m in divisors(N)
          if all(pow(A, i, m) != 1 for i in range(1, PERIOD)) and m > 1}


def analytic():
    """Rectangle and logarithmic tail as in units5.py, over six shifts."""
    m = N
    ids, reps, old = orbits(m)
    points = [tuple(k*w % m for w in NW) for k in range(m)]
    phase = phase6()
    tol = arb(2)**(32-ctx.prec)
    with ctx.extraprec(48):
        beta, _ = embedding()
        lam = beta**(-UNIT_POWER)
        T, S = (lam-1)/19, (1-1/lam)/19
        q, p = e(T), e(S)
        u, v = abs(q), abs(p)
        require(0 < u < 1 and 0 < v < 1, "periods")
        w = e(arb(1)/19)

        # Remove the rectangle 0 <= i < 2, 0 <= j < 24 before summation.
        factors = [x*y for x in powers(q, 2) for y in powers(p, 24)]
        step, block = 64, 1
        while True:
            M = step*block
            tail = sum(2*r**(M+1)/((M+1)*(1-r)*(1-u)*(1-v))
                       for r in (u**2, v**24, u**2*v**24))
            if tail < tol:
                break
            block += 1
        coeff = []
        for i in range(1, M+1):
            t, s = q**i, p**i
            a, b = t**2, s**24
            g = (a+b-a*b)/(i*(1-t)*(1-s))
            coeff.append((g*(w**(i % 19)-1), g*(w**((-i) % 19)-1)))
        table = acb_mat([[coeff[j*step+i][l] for l in range(2) for j in range(block)]
                         for i in range(step)])

        vals = [[acb(0), acb(0)] for _ in reps]
        side = [[acb(1), acb(1)] for _ in reps]
        chunk = 384
        for start in range(1, m, chunk):
            aa = [e((r+t*T+s*S)/m) for r, t, s in points[start:start+chunk]]
            require(all(abs(a) < 1 for a in aa), "strip")
            rows = acb_mat([powers(a, step) for a in aa])*table
            for i, a in enumerate(aa):
                j = ids[i+start]
                high = powers(a**step, block)
                vals[j][0] += a*sum(rows[i, b]*x for b, x in enumerate(high))
                vals[j][1] += a*sum(rows[i, b+block]*x for b, x in enumerate(high))
                raw = prod(1-h*a for h in factors)
                for l, c in enumerate((a*w, a/w)):
                    side[j][l] *= raw/prod(1-h*c for h in factors)

        err = arb(0, (2*PERIOD*tol).upper())
        pad = acb(err, err)
        result = {}
        for i, k in enumerate(reps):
            if i in old:
                continue
            j = ids[m-k]
            z = w**int(phase[k])*(vals[i][0]-vals[j][1]+pad).exp()*side[i][0]/side[j][1]
            for a in range(PERIOD):
                result[k*pow(A, a, m) % m] = z
        require(len(result) == PERIOD*(len(reps)-len(old)), "primitive-period points")
        return result


def grid(m):
    dims = [2]+[t for a, t in LEVELS[m]]
    rows = []
    for index in product(*(range(d) for d in dims)):
        k = prod(pow(a, i, m) for i, (a, t) in zip(index[1:], LEVELS[m])) % m
        rows.append((1-2*index[0], k*(N//m)))
    require(all(gcd(k, N) == N//m for s, k in rows), "unit labels")
    require(len(rows)*PERIOD == 2*sum(gcd(k, m) == 1 for k in range(m)), "class count")
    require(len({(s, k*pow(A, i, N) % N) for s, k in rows for i in range(PERIOD)}) == PERIOD*len(rows),
            "primitive labels")
    require(all(label((1, pow(a, t, m)), m) == (1, 1) for a, t in LEVELS[m]), "generator orders")
    return tuple(dims), rows


def arrays(z, m):
    dims, rows = grid(m)
    require(len(SHIFTS) == Q-1, "shift labels")
    for p, q in TABLES:
        require(all((sum(t**i for t in p)-sum(t**i for t in q)) % 19 == 0
                    for i in (1, 2)) and len(p) == len(q), "admissible test")
    labels = [pow(-6, j, 19) for j in range(18)]
    f = Poly([POS.count(t)-NEG.count(t) for t in labels])
    require(f.gcd(Poly([0, 1])**18-1) == 1, "cyclic invertibility")

    def mon(k, pos, neg):
        def val(t):
            if t == 0:
                return acb(1)
            s, c = SHIFTS[t]
            b = z[c*k % N]
            return b if s == 1 else 1/b
        return prod(val(t) for t in pos)/prod(val(t) for t in neg)

    tables = []
    for p, q in [((1,), ())]+TABLES:
        a = []
        for s, k in rows:
            v = mon(k, p, q)
            a.append(v if s == 1 else 1/v)
        tables.append(np.array(a, dtype=object).reshape(dims))
    require(all(abs(x) < 128 for x in tables[0].flat), "ratio bound")
    require(all(abs(x) < 512 for x in tables[1].flat), "anchor bound")
    return tables


def rev(x):
    return np.roll(np.flip(x), [1]*x.ndim, range(x.ndim))


def dft(x):
    y = x.copy()
    for i in range(x.ndim):
        a = np.moveaxis(y, i, -1)
        for idx in np.ndindex(a.shape[:-1]):
            a[idx] = acb.dft(list(a[idx]))
    return y


def proposal(x, real_factor=1):
    matched = [recover(z, x.size*real_factor) for z in (rev(dft(x))/x.size).flat]
    require(all(abs(a) < 2**36 for t in matched for a in t), "bounded coordinates")
    return np.array(matched, dtype=np.int64)


def candidate(data, real_factor=1):
    t = [dft(arr) for arr in data]
    zz = t[0]
    h = zz.size
    require(h < 2**16, "table size")
    corr = {}
    for i in range(len(t)):
        for j in range(i, len(t)):
            if i >= 2 and i != j:
                continue
            # C_ij(a) = sum_g x_i(g) x_j(g+a)
            row = proposal(rev(t[i])*t[j], real_factor)
            corr[i, j] = row
            if i != j:
                corr[j, i] = np.stack([rev(v.reshape(zz.shape)).ravel() for v in row.T], axis=-1)
    require(tuple(corr[0, 0][h//2]) == (h, 0, 0), "real-place bound")
    bc, _ = embedding()
    p = dft(np.array([a+b*bc+d*bc**2 for a, b, d in corr[1, 0].tolist()],
                     dtype=object).reshape(zz.shape))
    require(all(abs(x) > 0 for x in t[1].flat), "normality")
    require(all(abs(x) < arb(2)**(-300) for x in (p/rev(t[1])-zz).flat), "Fourier error")
    require(all(abs(x) > 0 for x in zz.flat), "normality of U")
    print("PASS", h, "Fourier bounds and integral anchor traces", flush=True)
    return corr


def character_reps(dims):
    """One character per orbit over the cubic, via the cyclotomic action."""
    seen = set()
    basis = tuple(v.ravel() for v in np.indices(dims, dtype=np.int64))
    for k in np.ndindex(*dims):
        if k in seen:
            continue
        d = lcm(*(a//gcd(a, b) for a, b in zip(dims, k)))
        for j in range(d):
            if gcd(j, d) == 1:
                seen.add(tuple((j*b) % a for b, a in zip(k, dims)))
        yield d, sum((d*y//a)*x for x, y, a in zip(basis, k, dims)) % d
    require(len(seen) == prod(dims), "character count")


def cmul(u, v, P):
    """Product in Z[beta,omega], with omega a root of P."""
    a, b, c = u
    x, y, z = v
    q = b*z+c*y
    return ((a*x+q) % P, (a*y+b*x+q+c*z) % P, (a*z+c*x+b*y+c*z) % P)


def invdenom(x, y, P):
    """Return a denominator of y/x, or zero when x vanishes."""
    a, b, c = x
    # Multiplication by x has rows (a,c,b), (b,a+c,b+c), (c,b,a+c).
    r = ((a+c)**2-b*(b+c)) % P
    s = (c*(b+c)-b*(a+c)) % P
    t = (b*b-c*(a+c)) % P
    norm = (a*r+c*s+b*t) % P
    require(cmul(x, (r, s, t), P) == (norm, Poly(), Poly()), "adjugate identity")
    if not norm:
        require(not any(x), "nonzero element of zero norm")
        return 0
    g, inv, _ = Rat(norm).xgcd(Rat(P))
    require(g == 1, "norm in cyclotomic field")
    u, d = inv.numer(), int(inv.denom())
    coeffs = cmul((r, s, t), y, P)
    common = gcd(d, *(int(((v*u) % P).content()) for v in coeffs))
    return d//common


def verify(corr, dims):
    denom, count = 1, 0
    for d, labels in character_reps(dims):
        P = Poly.cyclotomic(d)

        @lru_cache(None)
        def C(i, j):
            def evaluate(a):
                # Every partial bin sum is an integer of magnitude below
                # 2^16 * 2^36 = 2^52. Binary64 addition is exact here.
                v = np.bincount(labels, weights=a, minlength=d)
                return Poly(v.astype(np.int64).tolist()) % P
            return tuple(evaluate(a) for a in corr[i, j].T)

        require(cmul(C(1, 0), C(0, 1), P) == cmul(C(1, 1), C(0, 0), P), "norm identity")
        a = invdenom(C(1, 1), C(1, 0), P)
        require(a != 0, "primary denominator")
        for i in range(2, 1+len(TABLES)):
            require(cmul(C(1, 0), C(i, i), P) == cmul(C(1, i), C(i, 0), P),
                    "same candidate")
            a = gcd(a, invdenom(C(i, i), C(i, 0), P))
        denom = lcm(denom, a)
        count += 1
        C.cache_clear()
    require(denom < 2**40, "denominator")
    print("PASS", count, "character orbits, common denominator", denom, flush=True)
    return denom


def descend(z):
    for m, generators in LEVELS.items():
        print("level", m, "generators", generators, flush=True)
        tables = arrays(z, m)
        verify(candidate(tables), tables[0].shape)


if __name__ == "__main__":
    with ctx.workprec(384):
        ctx.threads = 4
        descend(analytic())
