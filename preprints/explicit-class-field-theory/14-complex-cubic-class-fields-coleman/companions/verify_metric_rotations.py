"""Finite tests for rational rotations of the three metric rows of Paper 14.

Run python3 -IBO verify_metric_rotations.py. No external data or packages.
The actual algebraic norm and lattice index statements for A_n are inputs
from the paper. A reduction at 379 tests the obstruction at seven directly.
"""
from math import gcd, isqrt

N = 486
LEVELS = (3, 9, 27)


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


def mul(z, w):
    """Integer pairs in Z[omega] with omega^2 + omega + 1 = 0."""
    a, b = z
    x, y = w
    return (a*x-b*y, a*y+b*x-b*y)


def power(z, n):
    t = (1, 0)
    while n:
        if n & 1:
            t = mul(t, z)
        z = mul(z, z)
        n //= 2
    return t


def norm(z):
    a, b = z
    return a*a + b*(b-a)


def evaluate(row):
    """Evaluate the generator at omega^{-1}."""
    a, b, c = (sum(row[i::3]) for i in range(3))
    return (a-b, c-b)


def project(row, d):
    return [sum(row[i::d]) for i in range(d)]


def level_three_reduction():
    """Direct unit calculation in the residue field specified in phase_degrees.tex."""
    p, t, d, w = 379, 186, 116, 140
    require(all(p % k for k in range(2, isqrt(p)+1)), "primality")
    require((t**3+t-1) % p == (d*d+2+t) % p == 0, "sextic embedding")
    require((3*t*t+1) % p and 2*d % p and (3*w*w-3) % p, "simple roots")
    units = []
    for _ in range(3):
        require((w**3-3*w+1) % p == 0, "cyclotomic embedding")
        trace = (20-13*t-22*t*t + (-1+3*t*t)*w + (-7+5*t+7*t*t)*w*w)
        b = (4-19*t+17*t*t + (2*t-3*t*t)*w + (-2+7*t-6*t*t)*w*w)
        require((trace**2-d*d*b*b-4) % p == 0, "Pell identity")
        units.append(pow((trace+b*d)*pow(2, -1, p), 2, p))
        w = (w*w-2) % p
    require(w == 140 and units == [91, 87, 67], "three images of A")
    u = ((t+t*t+d)*pow(2, -1, p)) % p
    require((units[0]*units[1]*units[2]-pow(u, 4, p)) % p == 0, "base norm")
    witness = units[0]*units[1]**2*units[2]**4 % p
    require(witness == 45 and pow(witness, 54, p) == 119, "seventh power witness")
    return units


def check(m, units):
    D = m*m-m+1
    require(N % 486 == 0 and D % 49 == 7 and gcd(D, 6) == 1, "denominator")
    e = D**N
    a, b = power((m, 1), 2*N)
    require(norm((a,b)) == e*e, "determinant")
    require((a-e) % 27 == b % 27 == 0, "congruence for all levels")
    trace = (2*(a-e)-b, -(a-e)-b, 2*b-(a-e))
    require(sum(trace) == 0, "augmentation of correction")
    old = [e]
    for s in LEVELS:
        row = [trace[i % 3]//s for i in range(s)]
        row[0] += e
        require(sum(row) == e, "constant Fourier mode")
        require(project(row, s//3) == old, "downward norm")
        require(project([row[0]] + row[:0:-1], s//3) ==
                [old[0]] + old[:0:-1], "dual norm")
        require(evaluate(row) == (a,b), "primitive cubic Fourier mode")
        require(evaluate([row[0]] + row[:0:-1]) == (a-b,-b), "conjugate mode")
        # In the cyclic group ring, (X^3-1)(row-e) = 0.
        correction = [row[0]-e] + row[1:]
        require(correction[3:] + correction[:3] == correction, "higher modes")
        require(all(gcd(r,D) == 1 for r in row[:3]+row[3:4]), "full denominator")
        if m == 3:
            # For the larger case the Fourier identities above prove orthogonality.
            for k in range(s):
                dot = sum(row[i]*row[(i+k) % s] for i in range(s))
                require(dot == (e*e if k == 0 else 0), "cyclic orthogonality")
        base = project(row, 3)
        for j in range(3):
            exponents = [base[(i-j) % 3] % 7 for i in range(3)]
            c = exponents[0]
            require(c and exponents == [c, 2*c % 7, 4*c % 7], "row modulo 7")
            y = 1
            for u, k in zip(units, exponents):
                y = y*pow(u,k,379) % 379
            require(pow(y,54,379) != 1, "not a seventh power")
        old = row
    if m == 3:
        require(e == 7**486, "pure prime-power example")
    else:
        require(m == 3+49*10**190, "near example")
        # The squared distance check uses only integers.
        require(0 < norm((a-e,b))*10**376 < e*e, "0 < |z-1| < 10^-188")
        # Archimedean log estimates use the published size bounds on ROWS_27 and h.
        max_f = 53*5_000_000*2**(26*26*27)
        require(21*max_f < 2**19000, "V and reciprocal house bound")
        require(9*(2*19000+4) < 400000, "compatible complex logs")
        require(4*400000 < 10**(188-181), "relative error < 10^-181")
    print(f"PASS m={m if m == 3 else '3+49*10^190'} N={N} "
          f"bits(e)={e.bit_length()} v7(e)={N} levels={LEVELS}")


if __name__ == "__main__":
    residues = level_three_reduction()
    check(3, residues)
    check(3+49*10**190, residues)
