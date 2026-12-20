"""Finite orbit and separation checks for degree criteria on the phases.

Run python3 -B verify_phase_degrees.py in the Paper 14 companion directory.
Requires python-flint and the existing algebraic coefficient tables.
"""

from collections import Counter
from fractions import Fraction
from itertools import permutations, product
from math import factorial, isqrt, prod

from flint import acb, arb, ctx

from verify_base_phase import base_product
from verify_quartic_transfer import (
    cubic_roots_D31, decompress_T27_b27, eval_table, require,
)


# Pullback convention: an entry -j in g selects the negative of x_j.
ID = (1, 2, 3)
KAPPA = (2, 1, -3)
H = {tuple(a*b for a, b in zip(p, s))
     for p in permutations(ID) for s in product((-1, 1), repeat=3)}
H1 = {g for g in H if abs(g[0]) == 1}


def act(g, x):
    return tuple(x[i-1] if i > 0 else -x[-i-1] for i in g)


def stabilizer(x):
    return {g for g in H if act(g, x) == x}


def generate(gens):
    group = {ID}
    todo = [ID]
    while todo:
        g = todo.pop()
        for h in gens:
            k = act(g, h)
            if k not in group:
                group.add(k)
                todo.append(k)
    return group


def odd_shift_possible(x, y):
    # A shift must preserve zeros and equality up to sign. It cannot
    # send a nonzero coordinate to its negative (odd order).
    for i, a in enumerate(x):
        if (a == 0) != (y[i] == 0) or (a != 0 and a == -y[i]):
            return False
        for j, b in enumerate(x):
            if (a == b) != (y[i] == y[j]) or (a == -b) != (y[i] == -y[j]):
                return False
    return True


def orbit_checks():
    require(len(H) == 48 and len(H1) == 16 and act(KAPPA, KAPPA) == ID,
            "signed groups")
    axis, diagonal = (1, 0, 0), (1, 1, 1)
    pure = set(permutations(ID))
    even = {g for g in H if prod(g) > 0}
    require(stabilizer(axis) == {g for g in H if g[0] == 1}, "axis stabilizer")
    require(stabilizer(diagonal) == pure, "equal coordinate stabilizer")
    for x, size, target in ((axis, 8, H), (diagonal, 6, even)):
        A, B = stabilizer(x), stabilizer(act(KAPPA, x))
        require(len(A) == size and len(B) == size, "stabilizer orders")
        require({act(KAPPA, act(g, KAPPA)) for g in A} == B, "conjugation")
        require(generate(A | B) == target, "paired stabilizers")
        neg = tuple(-a for a in x)
        line = {g for g in H if act(g, x) in (x, neg)}
        require(len(line) == 2*size, "unoriented line")
        if x == axis:
            require(line == H1, "relative signed group")

    # Three formal labels suffice for the nonzero coordinates modulo sign.
    # This classifies equality patterns, not arbitrary additive relations.
    patterns = overlaps = 0
    for x in product(range(-3, 4), repeat=3):
        if x[0] == -x[1]:  # x_1 + x_2 = w != 0
            continue
        patterns += 1
        k = sum(a != 0 for a in x)
        full = {act(g, x) for g in H}
        rel = {act(g, x) for g in H1}
        for size, X in ((len(full), x), (len(rel), x[1:])):
            mult = Counter(map(abs, X))
            require(size*prod(factorial(r) for r in mult.values()) ==
                    2**k * factorial(len(X)), "orbit count")
        require((len(full) % 4 != 0) == (k == 1), "parity")
        require((len(rel) < 4) == (x[1:] == (0, 0)), "relative minimum")
        if len(full) < 12:
            require((len(full) == 6 and k == 1) or
                    (len(full) == 8 and x[0] == x[1] and abs(x[0]) == abs(x[2])),
                    "small absolute orbit")
        for g in H:
            y = act(g, x)
            if y == x or not odd_shift_possible(x, y):
                continue
            if act(g, act(g, y)) != x:  # an odd overlap has order three
                continue
            overlaps += 1
            require(len(full) == 48 and k == 3 and len(set(map(abs, x))) == 3,
                    "overlap with a cyclic shift")
    require(patterns == 294 and overlaps > 0, "enumeration")
    print(f"PASS 48 signed permutations, 16 over K, {patterns} patterns, "
          f"{overlaps} possible order-three overlaps.")


def check_smoothing(t, W):
    # Direct finite products and a rational upper bound for the omitted
    # logarithms as in verify_base_phase.py. No stored gamma logs.
    b = Fraction(4, 5)
    require((-2*arb.pi()/25).exp()*5 < 4 and 2*b**100 < 1, "strip tail")
    P = {}
    for q, k, s in ((13, 7, 1), (17, 8, -1)):
        P[q] = base_product(t, q, 100)
        require(abs(P[q]*W**k - s)*10**8 < 1, f"finite base smoothing {q}")
        tail = 5*(q+1)*8*b**100/(1-b)**2
        bound = Fraction(1, 10**8) + (1+Fraction(1, 10**8))*tail/(1-tail)
        require(tail < 1 and bound*10**5 < 1, f"full base smoothing {q}")
        r = W.conjugate()/W
        for exponent in (k, 2*k):
            for sign in (-1, 1):
                require(2*abs(r**exponent - sign) > 1, "base conjugate")
    require(abs(P[13]**9/P[17]**8/W-1)*1000 < 1, "finite base product")
    tail = 5*(9*14+8*18)*8*b**100/(1-b)**2
    require(500*(Fraction(1,1000)+Fraction(1001,1000)*tail/(1-tail)) < 1,
            "full base product")
    print("PASS base P13, P17 within 10^-5 of signed powers, B within 1/500.")


def smooth(values, j, q):
    if q == 1:
        return values[j]
    m = len(values)
    i = next(i for i in range(m) if pow(2, i, 3*m) in (q % (3*m), -q % (3*m)))
    return values[(j+i) % m]**(-1 if q == 13 else 1) / values[j]**q


def modular_traces(T, b):
    # A simultaneously split prime. The two signs of each radical
    # exchange a unit with its inverse and give the same trace.
    p, z = 8101, 211
    require(all(p % k for k in range(2, isqrt(p)+1)), "prime 8101")
    require(pow(z, 81, p) == 1 and pow(z, 27, p) != 1, "order 81")
    traces = dict.fromkeys((1, 3, 9, 27), 0)
    pairs = {m: [0]*m for m in traces}
    metrics = dict.fromkeys(traces, 0)
    for t, d in ((345, 2188), (2658, 2731), (5098, 1611)):
        require((t**3+t-1) % p == (d*d+2+t) % p == 0, "split roots")
        base = -(t+t*t+d)*pow(2, -1, p) % p
        top = []
        for j in range(27):
            x = pow(z, 2**j, p)
            w = (x + pow(x, -1, p)) % p

            def evaluate(tab):
                return sum(c * t**(i%3) * pow(w, i//3, p)
                           for i, c in enumerate(tab)) % p

            a, h = evaluate(T), d*evaluate(b)
            require((a*a-h*h-4) % p == 0, "modular norm")
            top.append(pow((a+h)*pow(2, -1, p), 2, p))
        require(prod(top) % p == pow(base, 4, p), "modular base norm")
        for m in traces:
            values = [base] if m == 1 else [prod(top[j::m]) % p for j in range(m)]
            for j, v in enumerate(values):
                a = (v+pow(v, -1, p)) % p
                metrics[m] = (metrics[m] + pairs[m][j]*a) % p
                pairs[m][j] += a
            traces[m] = sum(pairs[m]) % p
    require(metrics == {1: 8100, 3: 3182, 9: 2356, 27: 5925}, "metric traces")
    print("PASS squared-modulus traces mod 8101:", metrics)
    require(traces == {1: 2, 3: 4464, 9: 2058, 27: 4351}, "nonzero traces")
    return traces


def phase_checks():
    ctx.dps = 260
    r, t, d = cubic_roots_D31(260)
    require(r.lower()**3 + r.lower() < 1 < r.upper()**3 + r.upper(), "real root")
    dr = acb(0, (2+r).sqrt())
    W, U = -(t+t*t+d)/2, -(r+r*r+dr)/2
    require(abs(W) > 1 and abs(U).contains(1), "base embeddings")
    check_smoothing(t, W)
    T, b, _ = decompress_T27_b27()
    residues = modular_traces(T, b)
    top, real = [], []
    for j in range(27):
        w = 2*(2*arb.pi()*pow(2, j, 81)/81).cos()
        for theta, radical, values in ((t, d, top), (r, dr, real)):
            v = (eval_table(T, theta, w)+eval_table(b, theta, w)*radical)/2
            values.append(v**2)
    require(prod(top).overlaps(W**4) and prod(real).overlaps(U**4), "base norms")
    count = 0
    for m in (1, 3, 9, 27):
        ws = [W] if m == 1 else [prod(top[j::m]) for j in range(m)]
        us = [U] if m == 1 else [prod(real[j::m]) for j in range(m)]
        require(all(abs(u).contains(1) for u in us), "real-place images")
        trace = 2*sum(w+1/w for w in ws).real + sum(u+1/u for u in us).real
        integer = trace.unique_fmpz()
        require(integer is not None and integer % 8101 == residues[m], "trace")
        print(f"m={m}: absolute trace of W+1/W = {integer} (mod 8101: {residues[m]})")
        for j, q in product(range(m), (1, 13, 17)):
            z, u = smooth(ws, j, q), smooth(us, j, q)
            for e, sign in product((-1, 0, 1), (-1, 1)):
                diff = abs(z.conjugate()/z * u**e - sign)
                scale = 100 if m == q == 1 else 10**4
                require(scale * diff > 1, f"separation m={m},j={j},q={q},e={e},s={sign}")
                count += 1
    require(count == 720, "number of comparisons")
    print("PASS 240 phase inequalities and 480 smoothed inequalities at R=1,9,27,81.")


if __name__ == "__main__":
    orbit_checks()
    phase_checks()
    print("PASS finite checks only. No analytic algebraicity or exact phase is inferred.")
