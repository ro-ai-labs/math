#!/usr/bin/env python3
"""Integer checks for the cyclic trace labels at discriminant -23.

Run python3 -IBO verify_cyclic_labels.py.  No numerical gamma evaluations.
All cycles are tuples of (m X_i, m t_i) with a specified common denominator m.
"""

from collections import Counter
from itertools import product
from math import gcd


def require(condition, label):
    if not condition:
        raise ArithmeticError(label)


# Multiplication by lambda in (1,T,S), and the identity.
L = ((1, -1, 0), (19, -8, 1), (0, -1, 0))
I = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
ZERO = (0, 0, 0)
PRIMES = (2, 3, 5, 7, 11, 13)


def cross(u, v):
    a, b, c = u
    x, y, z = v
    return b*z - c*y, c*x - a*z, a*y - b*x


def dot(u, v):
    return sum(a*b for a, b in zip(u, v))


def mul(A, B):
    return tuple(tuple(dot(row, col) for col in zip(*B)) for row in A)


def add(A, B, k=1):
    return tuple(tuple(x + k*y for x, y in zip(a, b)) for a, b in zip(A, B))


def det(A):
    return dot(A[0], cross(A[1], A[2]))


def step(x, t, s, m):
    return (x - t) % m, (19*x - 8*t + s) % m, -t % m


def orbit(n, start, m):
    """Start with the three fractional coordinates of w multiplied by m."""
    x, t, s = start
    pairs = []
    for _ in range(n):
        pairs.append((x, t))
        x, t, s = step(x, t, s, m)
    require((x, t, s) == start, "cycle closure")
    return tuple(pairs)


def phase(cycle, m):
    """Compute each u_i=b_i+e_i T and the exponent of zeta^r."""
    total = 0
    for i, (x, t) in enumerate(cycle):
        y, v = cycle[(i + 1) % len(cycle)]
        b, rem = divmod(x - y - t, m)
        require(not rem, "u_i constant coordinate")
        e, rem = divmod(19*x - 8*t - cycle[i-1][1] - v, m)
        require(not rem, "u_i T coordinate")
        total += e - 10*b
    return total % 19


def cubic_cycles():
    """Yield (j,k,cycle), m=2071, w=j/19+k(1+65T-62S)/109."""
    for j in range(19):
        for k in range(109):
            cycle = tuple(((109*j + 19*v*k) % 2071, 19*((1-45)*v*k % 109))
                          for v in (1, 45, 63))
            yield j, k, cycle


def check_cubic():
    require(step(1, 65, 47, 109) == tuple(45*z % 109 for z in (1, 65, 47)),
            "order-109 generator")
    require((45**2 % 109, 45**3 % 109) == (63, 1), "order-three action")
    residues = set()
    for j, k, c in cubic_cycles():
        # T/(lambda^3-1) has numerators (49,133,-95) at denominator 2071.
        d = (763*j + 1691*k) % 2071
        require((13*d % 19, 37*d % 109) == (j, k), "cubic CRT coordinates")
        residues.add(d)
        start = tuple(d*z % 2071 for z in (49, 133, -95))
        require(c == orbit(3, start, 2071), "cubic shift coordinates")
        require(phase(c, 2071) == 3*j % 19, "cubic multiplier")
    require(len(residues) == 2071, "all cubic classes")


def check_all_labels(n, D, N):
    # For 1 <= n <= 5, T/D_n generates the entire additive label group.
    # The second column of -adj(D) equals N times its coordinate vector.
    generator = cross(D[0], D[2])
    require(tuple(dot(row, generator) for row in D) == (0, N, 0), "generator")
    require(gcd(N, *generator) == 1, "exact additive order")
    counts = Counter()
    for d in range(N):
        start = tuple(d*z % N for z in generator)
        c = orbit(n, start, N)
        r = phase(c, N)
        require(r == d % 19, "residue multiplier")
        if n == 2:
            j, k = d*10 % 19, -d % 7
            require(c[0] == ((7*j + 76*k) % N, 19*k), "quadratic shift")
            require(r == 2*j % 19, "quadratic multiplier")
        period = next((i for i in range(1, n) if c[i] == c[0] and
                       c[i-1][1] == c[-1][1]), n)
        require((period == 1) == any(t == 0 for x, t in c), "walls through n=5")
        counts[period] += 1
    return counts


def check_split(n, D, Q, N):
    # Q = 1+L+...+L^(n-1). The q-part is the 1/19 shift.
    # On ker(D) modulo Z^3 the two complementary projections are
    # E = n^{-1} Q and I-E.  Verify the image of E on generators D^{-1} e_j.
    require(mul(add(L, I, -1), Q) == D and det(Q)*19 == N, "geometric sum")
    require(gcd(n, 19) == 1 and gcd(det(Q), 19) == 1, "coprime factors")
    inv = pow(n, -1, 19)
    for i in range(3):
        v = tuple(-x for x in cross(D[i-2], D[i-1]))
        require(tuple(dot(row, v) for row in D) == tuple(N*x for x in I[i]),
                "adjugate")
        # d is respectively 1/T, 1, 1/lambda on these three generators.
        r = (-10, 1, 1)[i]
        j = inv*r % 19
        proj = tuple(inv*dot(row, v) % N for row in Q)
        require(proj == (j*(N//19), 0, 0), "projection onto constant orbit")
        z = tuple(a-b for a, b in zip(v, proj))
        require(all(dot(row, z) % N == 0 for row in Q), "complementary shift")
        c = orbit(n, tuple(a % N for a in v), N)
        require(phase(c, N) == r % 19 == n*j % 19, "Fourier multiplier")
        require(phase(orbit(n, tuple(a % N for a in z), N), N) == 0,
                "complementary multiplier")
    if n in PRIMES:
        require((det(Q)-1) % n == 0, "orbits in each prime-length class")


def height(x, m):
    # The prescribed signs for A=(1,2,-3), with a negative height at zero.
    return -1 if 19*x in (0, m, 2*m, 16*m) else 1


def check_lift(c, m, r):
    # rho = Im S / Im T is the positive root of z^3+7z^2+12z-1.
    # Since 0 < rho < 1/2, in each displacement sum the first sign
    # dominates the entire tail for these heights (+1 or -1).
    walls = [i for i, (x, t) in enumerate(c) if t == 0]
    lifted = tuple((x, t if t else m*(height(x, m) > 0)) for x, t in c)
    require(phase(lifted, m) == r, "selected lift multiplier")
    constant = len(walls) == len(c)
    if constant:
        require(len(set(lifted)) == 1, "no mixed corners")
    else:
        # A singular wall change would require t_i=t_{i-1}=0
        # and X_i in +/- A/19.  Test every simultaneous wall.
        for i in walls:
            require(c[i-1][1] or 19*c[i][0] % m, "exceptional wall")
        # For each nonconstant orbit through t_0=0, check every lift
        # and the inward sign at every incident face.
        valid = 0
        for bits in product((0, m), repeat=len(walls)):
            trial = list(c)
            inside = True
            for i, b in zip(walls, bits):
                x = c[i][0]
                trial[i] = (x, b)
                inside &= (2*b-m)*height(x, m) > 0
            require(phase(trial, m) == r, "wall multiplier")
            if inside:
                valid += 1
                require(tuple(trial) == lifted, "displaced wall")
        require(valid == 1, "unique surviving lift")
    return lifted


def check_walls(n, D):
    # With t_0=0 the shift is (X,0,s).  The Smith index of the
    # two columns below is the number of such points on the torus.
    a, _, b = zip(*D)
    m, h = gcd(*a), gcd(*b)
    require(m*h == gcd(*cross(a, b)) and not m % h, "rectangular wall group")
    # Thus 0<=X<1 of denominator m and 0<=s<1 of denominator h
    # give distinct points exhausting the wall group.
    orbits = {}
    seen_example = False
    for x, z in product(range(m), range(h)):
        start = (x, 0, z*(m//h))
        c = orbit(n, start, m)
        d = [dot(row, start) for row in D]
        require(all(a % m == 0 for a in d), "integral residue")
        r = ((-10*d[0]+d[1]+d[2])//m) % 19
        require(phase(c, m) == r, "wall exponent")
        lift = check_lift(c, m, r)
        rotations = {c[i:]+c[:i] for i in range(n)}
        key = min(rotations)
        if key not in orbits:
            orbits[key] = (len(rotations), sum(t == 0 for x, t in c))
        if n == 7 and x == 0 and 2*z == h:
            # w=S/2. The three boundary parameters have indices 0,2,3.
            pairs = ((0, 0), (0, 1), (1, 0), (1, 0), (1, 1), (0, 1), (1, 1))
            require(c == tuple((u*m//2, v*m//2) for u, v in pairs), "S/2 cycle")
            require(tuple(2*t//m for x, t in lift) == (0, 1, 2, 2, 1, 1, 1),
                    "mixed lift of S/2")
            seen_example = True
    require(n != 7 or seen_example, "missing n=7 example")
    require(sum(period*walls//n for period, walls in orbits.values()) == m*h,
            "wall incidences")
    total = sum(period for period, walls in orbits.values())
    require(sum(period == 1 for period, walls in orbits.values()) == 19,
            "constant cycles")
    return m*h, total-19


def check():
    # Traces of lambda^n and lambda^(-n), from the two cubic recurrences.
    # The determinant of L^n-I is negative at every positive n.
    f, g = [3, -7, 25], [3, 12, 158]
    power = I
    Q = (ZERO, ZERO, ZERO)
    exact = {}
    print(" n   norm(D_n)         exact orbits     wall t0   nonconstant labels on walls")
    for n in range(1, 16):
        if n >= 3:
            f.append(-7*f[-1] - 12*f[-2] + f[-3])
            g.append(12*g[-1] + 7*g[-2] + g[-3])
        Q = add(Q, power)
        power = mul(L, power)
        D = add(power, I, -1)
        N = g[n]-f[n]
        require(N == -det(D) > 0, "norm recurrence")
        exact[n] = N - sum(count for d, count in exact.items() if not n % d)
        require(exact[n] > 0 and exact[n] % n == 0, "least periods")
        if n in PRIMES:
            require(exact[n] == N-19, "prime-length decomposition")
        check_split(n, D, Q, N)
        if n <= 5:
            require(check_all_labels(n, D, N) ==
                    {d: count for d, count in exact.items() if not n % d},
                    "enumerated least periods")
        first, total = check_walls(n, D)
        print(f"{n:2d} {N:17d} {exact[n]//n:18d} {first:10d} {total:12d}")
    check_cubic()
    print("OK: all labels n=1..5, all walls and projection generators n=1..15,")
    print("    cubic coordinates and mixed lift at w=S/2, n=7.")


if __name__ == "__main__":
    check()
