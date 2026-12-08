"""Run python3 nonsquare_trace_census.py [upper-prime-limit] for complete orbit histograms."""
import json
import sys
from collections import Counter

from sextic_zeta_reconstruction import character_table, primes_through, quadratic_class_number


def census(p):
    chi = character_table(p)
    cubes = [x**3 % p for x in range(p)]
    scales = sorted(x for x in set(cubes) if chi[x] == -1)
    b = next(x for x in range(2, p) if x not in cubes)
    bases = [b, b*b % p]
    hist = [Counter(), Counter()]
    fixed = {}
    for c in scales:
        other = pow(c, -1, p)
        if c > other:
            continue
        def trace(a, u):
            affine = sum(1 + chi[(a+x)*(a+u*x) % p] for x in cubes)
            return p+1-affine-(1+chi[u])
        traces = [trace(a, c) for a in bases]
        assert traces == [trace(a, other) for a in bases]
        assert traces[0] == -traces[1]
        for table, s in zip(hist, traces):
            assert (s+p-1) % 12 == 0 and s*s < 12*p
            table[s] += 1
        if c == other:
            fixed[c] = traces
    assert list(fixed) == ([p-1] if p % 12 == 7 else [])
    assert sum(hist[0].values()) == ((p-1)//6 + len(fixed))//2
    assert 4*hist[0][0] == (quadratic_class_number(-3*p) if p % 12 == 1 else 0)
    if p == 37:
        assert bases == [2, 4] and hist == [{-12: 1, 0: 2}, {0: 2, 12: 1}]
    return dict(p=p, bases=bases, histograms=[sorted(h.items()) for h in hist], singleton=fixed)


if __name__ == '__main__':
    limit = int(sys.argv[1]) if len(sys.argv) > 1 else 193
    print(json.dumps([census(p) for p in primes_through(limit) if p > 7 and p % 3 == 1], indent=2))
