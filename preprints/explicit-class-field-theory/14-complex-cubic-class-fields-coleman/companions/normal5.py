"""Period five. Complete normality via dominance and exact nonvanishing tests.

Run python3 -BO normal5.py with python-flint 0.9.0. In the combined replay
verify(z, pure) reuses the values returned by pure5.verify(z).
"""
from math import gcd, isqrt

from flint import acb, arb, ctx

from inertia5 import crt, norm, residue
from pure5 import A, B, N, classes, dft, shift, verify as pure_tables
from units5 import analytic
from verify_cyclic_trace import require

# p, root modulo p, coefficients of a positive generator in 1,beta,beta^2.
PRIMES = (
    (5, 2, (-1, 1, 1)),
    (7, 5, (1, -1, 1)),
    (11, 6, (-1, 1, 2)),
    (17, 5, (-1, 2, 1)),
    (19, 6, (-2, 1, 2)),
    (23, 3, (-1, 2, 2)),
    (23, 10, (2, -1, 1)),
)


def prime(p):
    return all(p % j for j in range(2, isqrt(p)+1))


def check_primes():
    roots = {(p, u) for p in range(5, 28) if prime(p)
             for u in range(p) if (u**3-u-1) % p == 0}
    require(roots == {(p, u) for p, u, b in PRIMES}, "all degree-one primes below 28")
    for p, u, b in PRIMES:
        require(norm(b) == p and residue(b, u, p) == 0, "positive generator")


def sizes(v):
    # The first comparison only proposes a largest entry. Dominance is
    # always verified by ball arithmetic against every other entry.
    a = [abs(z) for z in v]
    i = max(range(len(a)), key=lambda j: float(a[j]))
    largest = a.pop(i)
    return largest, a


def all_powers(v, fourier, exceptional=False):
    largest, rest = sizes(v)
    ratios = [x/largest for x in rest]
    for j in range(1, 100):
        if sum(x**j for x in ratios) < 1:
            return j
        coeff = fourier([z**j for z in v])
        require(len(coeff) == len(v), "Fourier length")
        if exceptional and j == 1:
            # At norm 5149 the unscaled first power misses exactly one
            # quadratic character. Its square is in K and the norm forces 0.
            require(abs(coeff[27]) < arb("1e-100"), "quadratic coefficient")
            coeff = coeff[:27]+coeff[28:]
        require(all(abs(x) > 0 for x in coeff), ("resolvent", j, len(v)))
    raise ArithmeticError("dominance threshold")


def smoothings(m, v, fourier, translations, threshold, first, counts):
    require(all_powers(v, fourier, exceptional=(m == 5149)) == first, "first dominant power")
    largest, rest = sizes(v)
    lower = min(x.lower() for x in rest)
    require(lower > 0 and
            sum((x/largest)**threshold for x in rest)*largest/lower < 1,
            ("all large primes", m))
    num = tests = highest = 0
    for p in range(5, threshold):
        if not prime(p) or gcd(p, m) > 1:
            continue
        for perm in translations(p):
            require(sorted(perm) == list(range(len(v))), "translation")
            w = [z**p/v[i] for z, i in zip(v, perm)]
            n = all_powers(w, fourier)
            num += 1
            tests += n-1
            highest = max(highest, n)
    result = (num, tests, highest)
    require(result == counts, ("small primes", m, result))
    print("PASS complete normality", m, "small-prime tests", result)


def mixed_dft(values, a, b):
    # Ordering of the coordinates is C2, Ca, Cb (last coordinate fastest).
    v = list(values)
    require(len(v) == 2*a*b, "mixed table length")
    for n, step in ((b, 1), (a, b), (2, a*b)):
        if n == 1:
            continue
        for i in range(0, len(v), step*n):
            for j in range(i, i+step):
                s = slice(j, j+n*step, step)
                v[s] = acb.dft(v[s])
    return v


def verify(z, pure):
    check_primes()
    for m, n, threshold, first, checks in (
            (61, 4, 5, 3, (0, 0, 0)), (271, 6, 4, 2, (0, 0, 0)),
            (N, 180, 28, 9, (7, 5, 4))):
        lab, R, e = pure[m]
        ids = classes(m)[1]
        pos = {k: i for i, k in enumerate(lab)}

        def pure_translations(p):
            for q, u, b in PRIMES:
                if q == p:
                    j = pos[ids[residue(b, B, m)]]
                    yield [shift(i, j, n) for i in range(len(lab))]

        smoothings(m, R, lambda v: dft(v, n), pure_translations, threshold, first, checks)

    for m, a, b, threshold, first, ratio_first, checks in (
            (61, 12, 1, 404, 27, 3, (1800, 179, 17)),
            (271, 1, 54, 80, 19, 9, (2052, 933, 29)),
            (N, 12, 270, 16, 6, 5, (3, 2, 2))):
        lab, R, e = pure[m]
        ids = classes(m)[1]
        pos = {k: i for i, k in enumerate(lab)}
        group = [(s, crt(pow(32, i, 61), pow(6, j, 271)))
                 for s in (1, -1) for i in range(a) for j in range(b)]

        def key(r):
            return min(r*A**k % m for k in range(5))

        index = {(s, key(r)): i for i, (s, r) in enumerate(group)}
        require(len(index) == len(group) and key(crt(pow(32, a, 61), 1)) == key(1) and
                key(crt(1, pow(6, b, 271))) == key(1), "quotient generators")

        def translate(sign, t):
            return [index[s*sign, key(r*t)] for s, r in group]

        def mixed_translations(p):
            if m != N:
                for s, t in group:
                    yield translate(s, t)
            else:
                for q, u, w in PRIMES:
                    if q == p:
                        (s, i), = [(s, i) for s in (-1, 1) for i in range(9)
                                   if s*6**i % 19 == residue(w, 6, 19)]
                        yield translate(s, s*residue(w, B, N)*pow(B, -i, N) % N)

        def fourier(v):
            return mixed_dft(v, a, b)

        ratios = [z[N//m*r % N]**s for s, r in group]
        require(all_powers(ratios, fourier) == ratio_first, "mixed ratio normality")
        v = [(R[pos[ids[r % m]]]**e*z[N//m*r % N])**s for s, r in group]
        smoothings(19*m, v, fourier, mixed_translations, threshold, first, checks)
    print("PASS exactly one missing character at norm 5149 before smoothing")


if __name__ == "__main__":
    with ctx.workprec(768):
        z = analytic()
        verify(z, pure_tables(z))
