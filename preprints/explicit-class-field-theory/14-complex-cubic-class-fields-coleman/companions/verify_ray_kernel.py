#!/usr/bin/env python3
"""Exact signed multiquadratic kernel and all its traces. Run python3 -IBO."""
from fractions import Fraction as Q
from math import comb, gcd, isqrt, prod


def check(ok, *where):
    if not ok:
        raise ArithmeticError(where)


# The basis elements e_a are products of i, sqrt(3), sqrt(5), sqrt(7).
# Multiplication has e_a e_b = D[a & b] e_(a xor b).
ROOTS = (-1, 3, 5, 7)
G = range(16)
D = [prod(d for i, d in enumerate(ROOTS) if a >> i & 1) for a in G]
# Input (character mask, rational scale). The fourth character is 2 xor 4.
INPUTS = ((1, Q(1)), (2, Q(1, 2)), (4, Q(1, 2)), (6, Q(1, 4)), (8, Q(3, 8)))


def sign(a, g):
    return (-1)**((a & g).bit_count() % 2)


def local(a, q, n):
    if a == 1:                       # b(0)=1 and b(1)=i
        return Q(1)
    u = D[a]*q*q
    t = 1-u
    check(0 < abs(t) <= Q(1, 2), "small input", a)
    f = sum(comb(2*k, k)*(t/4)**k for k in range(n+1))
    check(f > 0 and abs(1-u*f*f) <= abs(t)**(n+1), "tail", a)
    return q*f                       # b(1)=q f e_a, principal root


def stage(j):
    data = [(a, local(a, q, 16+8*j)) for a, q in INPUTS[:j]]
    m = 1 << max(a.bit_length() for a, q in data)
    # P(g) = product_i (1 + lambda_i(g) b_i)/2. This equals the
    # Haar-normalized kernel m P(g) divided by the group size.
    rows = []
    for g in range(m):
        at_zero = prod((1+sign(a, g))//2 for a, q in data)
        check(at_zero == int(g == 0), "initial value", j, g)
        v = [Q(1)]+[Q(0)]*(m-1)
        for a, q in data:
            z = sign(a, g)*q
            v = [(v[k]+z*D[(k^a) & a]*v[k^a])/2 for k in range(m)]
        rows.append(v)

    # Recompute the tuple products independently by extracting square factors.
    fibres = [[] for _ in range(m)]
    for mask in range(1 << j):
        a, d, z = 0, 1, Q(1)
        for i, (k, q) in enumerate(data):
            if mask >> i & 1:
                a ^= k
                d *= D[k]
                z *= q
        r = isqrt(d//D[a])
        check(d == r*r*D[a], "radical", j, mask)
        fibres[a].append(z*r)
    out = []
    for a, fibre in enumerate(fibres):
        check(len(fibre)*m == 1 << j, "fibre size", j, a)
        avg = sum(fibre)/len(fibre)
        for k in range(m):
            fourier = sum(sign(a, g)*rows[g][k] for g in range(m))
            check(fourier == (avg if k == a else 0), "Fourier", j, a, k)
        out.append(avg)
    if j >= 4:
        check(all(len(set(f)) == 2 for f in fibres), "genuine redundancy", j)
    return out


def subgroups():
    groups = {frozenset({0})}
    for x in G:
        groups |= {H | {h ^ x for h in H} for H in groups}
    check(len(groups) == 67, "subgroups")
    return groups


def power_mod(x, p):
    def mul(v, w):
        y = [0]*len(G)
        for a in G:
            for b in G:
                y[a ^ b] += v[a]*w[b]*D[a & b]
        return [r % p for r in y]

    y, z, k = [1]+[0]*15, [r % p for r in x], p
    while k:
        if k & 1:
            y = mul(y, z)
        z = mul(z, z)
        k >>= 1
    return y


def ray_labels():
    # The signed ray group for 420 infinity, modulo squares.
    units = [u for u in range(420) if gcd(u, 420) == 1]
    labels = {}
    for u in units:
        c = (u-1)//2 % 2
        g = c
        for i, d in enumerate(ROOTS[1:], 1):
            bit = (pow(u, (d-1)//2, d) == d-1) ^ (c if d % 4 == 3 else 0)
            g |= bit << i
        labels[u] = g
    check(set(labels.values()) == set(G), "ray image")
    check({u for u in units if labels[u] == 0} == {u*u % 420 for u in units}, "squares")
    check(all(labels[u*v % 420] == labels[u] ^ labels[v] for u in units for v in units),
          "ray homomorphism")
    check(labels[419] == 1, "conjugation")
    return labels


def main():
    T = [Q(1)]
    for j in range(1, 6):
        new = stage(j)
        start = len(T)
        T.extend(new[start:])         # keep the trivial and all older coefficients
        print("stage", j, "order", len(T), "fibre", (1 << j)//len(T),
              "new", len(T)-start)
    check(len(T) == 16 and T[0] == 1, "coverage")
    eps = Q(1, 2**60)
    B = max(z.denominator for z in T)
    check(B & (B-1) == 0 and all(B % z.denominator == 0 for z in T), "dyadic")
    for a, z in enumerate(T):
        # T[a] e_a is within eps of i^(a mod 2), by exact squaring.
        check(z > 0 and (1-eps)**2 < abs(D[a])*z*z < (1+eps)**2, "phase", a)
    scale = len(G)*B
    coeff = [int(B*z) for z in T]
    orbit = {}
    for H in subgroups():
        dual = [a for a in G if all(sign(a, h) == 1 for h in H)]
        m = len(dual)
        check(m*len(H) == len(G) and eps < Q(1, 1024*m), "uniform bound")
        row = {}
        for g in G:
            coset = frozenset(g ^ h for h in H)
            # Verify the reference Fourier sum, split into real and i parts.
            for bit in (0, 1):
                total = sum(sign(a, g) for a in dual if a % 2 == bit)
                check(2*total == m*((0 in coset)+(-1)**bit*(1 in coset)), "C")
            # Triangle inequality now bounds each inverse-transform error by eps.
            v = tuple(len(H)*sign(a, g)*coeff[a] if a in dual else 0 for a in G)
            check(row.setdefault(coset, v) == v, "well defined")
        check(len(row) == m, "orbit size")
        orbit[H] = row
    check(orbit[frozenset(G)][frozenset(G)] == (scale,)+(0,)*15, "trace one")
    pairs = traces = 0
    for H, small in orbit.items():
        for J, large in orbit.items():
            if H < J:
                pairs += 1
                for c, target in large.items():
                    summands = [v for b, v in small.items() if b <= c]
                    check(tuple(map(sum, zip(*summands))) == target, "trace", H, J)
                    traces += 1

    # Find all Frobenius labels by Euler's criterion. Verify the pth-power
    # congruence in the radical algebra on the full orbit's identity entry.
    labels = ray_labels()
    primes = {}
    for p in range(11, 500, 2):
        if any(p % r == 0 for r in range(2, isqrt(p)+1)):
            continue
        g = sum(1 << i for i, d in enumerate(ROOTS) if pow(d, (p-1)//2, p) == p-1)
        check(labels[p % 420] == g, "reciprocity", p)
        primes.setdefault(g, p)
    check(len(primes) == len(G), "Frobenius coverage")
    for g, p in primes.items():
        check(power_mod(coeff, p) == [sign(a, g)*coeff[a] % p for a in G], "Frob", p)
    print("PASS", len(orbit), "quotients,", pairs, "strict inclusions,", traces,
          "coset traces, dyadic scale 2^"+str(scale.bit_length()-1)+", error < 2^-60")
    print("Frobenius primes in label order:", [primes[g] for g in G])


if __name__ == "__main__":
    main()
