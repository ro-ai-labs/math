"""Certified branches of the pure period-six gamma units.

Use pure_approx(Z) with the mixed table Z from descend6.analytic().
Run from a main guard for parallel workers, or pass jobs=1 for serial use.
The branch proof uses the simultaneous identities at all labels.
"""
from functools import lru_cache
from math import gcd, prod
from flint import acb, arb, ctx
from formula_orbit import PARAMS, Q, UNIT_POWER, BETA, I, add, adj, det, mm, mv, period_matrix
from orbit45 import powers
from pure4 import periods
from verify_cyclic_trace import e, require

PERIOD = 6
N, W, B, A, _ = PARAMS[PERIOD]
C = 1-A


def quotient(a, b):
    d = det(b)
    v = mm(a, adj(b))
    require(all(x % d == 0 for row in v for x in row), "integral quotient")
    return tuple(tuple(x//d for x in row) for row in v)


def setup():
    D = period_matrix(PERIOD)
    x2 = mm(BETA, BETA)
    d7 = add(add(I, BETA, -1), x2)
    d271 = add(add(I, I, 5), add(x2, BETA, -3))
    require((det(d7), det(d271)) == (7, 271), "small factors")
    return {det(v): v for v in (quotient(D, d271), quotient(D, d7), D)}


LEVELS = setup()


def chart(m):
    i = (A-1)*pow(Q, -1, m) % m
    j = i*pow(A, -1, m) % m
    require(all(x % m == 0 for x in mv(tuple(zip(*LEVELS[m])), (1, i, j))),
            "residue kernel")
    coord = mv(LEVELS[m], W)
    require(all(x % m == 0 for x in coord), "integral shifted label")
    x, y, z = [v//m for v in coord]
    r = (x+y*i+z*j) % m
    require(gcd(r, m) == 1, "primitive residue")
    return i, j, r


@lru_cache(None)
def classes(m):
    h = next(i for i in range(1, PERIOD*UNIT_POWER+1) if pow(B, i, m) == 1)
    require(h == PERIOD*UNIT_POWER and gcd(h, m) == 1, "fundamental period")
    require(all(gcd(pow(B, j, m)-1, m) == 1 for j in (1, 2, 3)), "orbit moments")
    ids, reps = {}, []
    for k in range(1, m):
        if k not in ids and gcd(k, m) == 1:
            reps.append(k)
            for i in range(h):
                ids[k*pow(B, i, m) % m] = k
    f = next(i for i in range(1, len(reps)+1) if ids[pow(C, i, m)] == 1)
    return h, ids, reps, f


DEGREE = 3
HEIGHT = 13*DEGREE
PREC = 192
SCALE = 1 << 112


def small_periods(m):
    lam, T, S = periods()
    i, j, r = chart(m)
    return lam, (T-i)/m, (S-j)/m, r


def _coefficients(args):
    m, start, stop, length = args
    with ctx.workprec(PREC):
        _, t, s, _ = small_periods(m)
        p, q = e(t), e(s)
        generators = (p, q, p**DEGREE, q**HEIGHT)
        hi = list(zip(*(powers(z**m, length) for z in generators)))
        low = [powers(z, stop-start) for z in generators]
        base = [z**start for z in generators]

        def pack(x):
            y = x*SCALE
            v = int((y.mid()+arb(1)/2).floor().unique_fmpz())
            require(abs(y-v) < 1, "coefficient enclosure")
            return v

        rows = []
        for j in range(stop-start):
            w, x, y, z = [a*b[j] for a, b in zip(base, low)]
            f, g = acb(0), acb(0)
            n = start+j
            for h, i, l, k in hi:
                p1, q1, r1, s1 = h*w, i*x, l*y, k*z
                d = (r1+s1-r1*s1)/(n*(1-p1)*(1-q1))
                f += p1*d
                g -= q1*d
                n += m
            rows.append((pack(f.real), pack(f.imag), pack(g.real), pack(g.imag)))
        return start, rows


def gamma_ratios(m, t, s, ids, jobs):
    p, q = e(t), e(s)
    u, v = abs(p), abs(q)
    require(0 < u < 1 and 0 < v < 1, "periods")
    length = 8
    while True:
        count = length*m
        den = (1-u**(count+1))*(1-v**(count+1))
        tail = 4*sum(r**(count+1)/((count+1)*(1-r)*den) for r in (u**DEGREE, v**HEIGHT))
        if tail < arb(2)**-47:
            break
        length += 8
    print("level", m, "truncation", length, "blocks", flush=True)
    pad = acb(arb(0, tail.upper()), arb(0, tail.upper()))
    coeff = [acb(0)]*m
    step = 4096
    tasks = [(m, j, min(j+step, m+1), length) for j in range(1, m+1, step)]
    if jobs > 1 and len(tasks) > 1:
        import multiprocessing as mp
        with mp.get_context("spawn").Pool(min(jobs, len(tasks))) as pool:
            chunks = pool.map(_coefficients, tasks)
    else:
        chunks = list(map(_coefficients, tasks))
    for j, rows in chunks:
        for i, (a, b, d, g) in enumerate(rows, j):
            coeff[i % m] += acb(arb(a, 1), arb(b, 1))/SCALE
            coeff[-i % m] += acb(arb(d, 1), arb(g, 1))/SCALE
    print("PASS", m, "Fourier coefficients", flush=True)
    freq = acb.dft(coeff)
    centres = [x*y for x in powers(p, DEGREE) for y in powers(q, HEIGHT)]

    def series(j):
        z = e(arb(j)/m)
        num, den = q/z, p*z
        return ((freq[-j]+pad).exp()*prod(1-h*num for h in centres)
                /prod(1-h*den for h in centres))

    base = series(0)
    return {j: series(j)/base for j in ids}


def initial(m, jobs=8):
    with ctx.workprec(PREC):
        lam, t, s, r = small_periods(m)
        h, ids, reps, _ = classes(m)
        values = gamma_ratios(m, t, s, ids, jobs)
        print("PASS", m, "gamma values", flush=True)
        a = [r*pow(A, i, m) % m for i in range(PERIOD)]
        b = [pow(B, i, m) for i in range(UNIT_POWER)]
        result = {}
        for k in reps:
            phi = [prod(values[k*g*x % m] for x in a) for g in b]
            w = prod(phi)**PERIOD/phi[0]**h
            u = (w.arg()*m/(2*arb.pi())+arb(1)/2).floor().unique_fmpz()
            require(u is not None, "unique branch")
            j = int(u)*pow(h, -1, m) % m
            root = e(arb(j)/m)
            require((root**h).overlaps(w), "branch check")
            x = lam**(PERIOD//2)*phi[0]*root
            require(abs(x/x.mid()-1) < arb(2)**-23, ("initial accuracy", k))
            result[k] = x
        return result


def refine(m, H, rough):
    """H[k] = product over t!=0 of Z((N/m)*k,t), indexed by beta representatives."""
    _, ids, reps, f = classes(m)
    sigma = {k: ids[C*k % m] for k in reps}
    centers = {k: rough[k].mid() for k in reps}
    a = {k: (centers[sigma[k]]/H[k]/centers[k]**Q).log() for k in reps}
    V = {}
    for k in reps:
        h, acc = k, acb(0)
        for _ in range(f):
            acc = Q*acc+a[h]
            h = sigma[h]
        require(h == k, "cyclic indices")
        x = centers[k]*(acc/(Q**f-1)).exp()
        require(abs(x/rough[k]-1) < arb(2)**-20, ("consistent branch", k, x, rough[k]))
        V[k] = x
    for k in reps:
        require((H[k]*V[k]**Q).overlaps(V[sigma[k]]), "power equation")
        require(abs(V[k]*V[ids[-k % m]]-1) < arb(2)**-20, "inversion")
    print("PASS", m, len(reps), "fundamental phases, minimum bits",
          min(x.rel_accuracy_bits() for x in V.values()), flush=True)
    return V


def mixed(Z, m):
    _, _, reps, _ = classes(m)
    return {k: prod(Z[(N//m)*(s*k*pow(B, -i, m) % m)]**s
                    for i in range(UNIT_POWER) for s in (-1, 1)) for k in reps}


def pure_approx(Z, jobs=8):
    """Return X indexed by global k at shift k*w, on every full-length orbit."""
    X = {}
    for m in LEVELS:
        _, ids, _, _ = classes(m)
        V = refine(m, mixed(Z, m), initial(m, jobs))
        for k, rep in ids.items():
            X[(N//m)*k] = V[rep]
    for k in range(1, N):
        if k in Z and N//gcd(k, N) not in LEVELS:
            m = N//gcd(k, N)
            require(pow(B, PERIOD*UNIT_POWER//2, m) == m-1, 'pure reflection')
            X[k] = acb(1)
    require(X.keys() == Z.keys(), "complete pure and mixed tables")
    return X


if __name__ == "__main__":
    from descend6 import analytic

    with ctx.workprec(384):
        ctx.threads = 4
        pure_approx(analytic())
