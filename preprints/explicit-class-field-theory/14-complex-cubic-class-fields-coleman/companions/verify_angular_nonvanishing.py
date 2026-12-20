"""Exact finite parts of the angular nonvanishing proof at discriminant -31.

Use python3 -B verify_angular_nonvanishing.py with numpy and python-flint.
All box bounds round outwards on a fixed grid. The only floating-point
step in those bounds proposes integer square roots and is checked exactly.
"""

from fractions import Fraction
from itertools import product
from math import gcd, isqrt

import numpy as np
from flint import acb, arb, ctx

from verify_lambert_ideals import backward, character, coordinates, forward, root


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


def norm(n, l, h):
    return (n**3 + 2*l*n*n + 6*h*n*n - l*l*n + 7*l*h*n + 13*h*h*n
            - 11*l**3 + 11*h*l*l + 11*h**3)


def derivatives(n, l, h):
    return (3*n*n+4*l*n+12*h*n-l*l+7*l*h+13*h*h,
            2*n*n-2*l*n+7*h*n-33*l*l+22*h*l,
            6*n*n+7*l*n+26*h*n+11*l*l+33*h*h)


def fibers(m):
    """Both signs of norm one, generated without scanning all m^3 points."""
    for sign in (-1, 1):
        for v in product(range(3), repeat=3):
            if (norm(*v)-sign) % 3:
                continue
            grad = derivatives(*v)
            i = next(i for i, t in enumerate(grad) if t % 3)
            j, k = (i+1) % 3, (i+2) % 3
            pts = np.array(v, dtype=np.int64).reshape(3, 1)
            q = 3
            while q < m:
                f = norm(*pts)-sign
                require(np.all(f % q == 0), "lift input")
                b = f//q
                out = []
                for u, w in product(range(3), repeat=2):
                    z = pts.copy()
                    z[j] += u*q
                    z[k] += w*q
                    z[i] += q*((-grad[i]*(b+u*grad[j]+w*grad[k])) % 3)
                    out.append(z)
                pts = np.concatenate(out, axis=1)
                q *= 3
            require(q == m and np.all(norm(*pts) % m == sign % m), "lift")
            yield pts


def periods():
    r = root()
    t = acb(-r/2, (1+3*r*r/4).sqrt())
    return (2+t)/11, (4-t*t)/11, t.arg()


def first_coefficient():
    tau, sigma, _ = periods()
    r = root()

    def term(v):
        n, l, h = coordinates(v)
        require(character(n) == 1, "unit orbit")
        return 1/(n*(l+n*tau)*(h+n*sigma))

    v = w = (1, 0, 0)
    total = term(v)
    for _ in range(120):
        v, w = forward(v), backward(w)
        total += term(v) + term(w)
    tail = 128*r**121/(1-r)
    b = -total.real/arb(31).sqrt()
    require(arb("-2.847") < b-tail and b+tail < arb("-2.846"), "b1")
    for p in (2, 5):
        require(all((t**3+t-1) % p for t in range(p)), "inert")
    print("PASS first coefficient", b, "error below", tail)


def direct():
    tau, sigma, psi = periods()
    pi = arb.pi()
    require(psi < arb("1.86") and 2*pi*min(tau.imag, sigma.imag) > arb("0.45"),
            "angles")
    for Q in (9, 27, 81, 243, 729):
        total = arb(0)
        for m, factor in ((Q, 3), (Q//3, -1)):
            data = np.concatenate(list(fibers(m)), axis=1)
            rows = data[:, np.argsort(data[0])]
            positions = np.searchsorted(rows[0], np.arange(m+1))
            for n in range(1, 730):
                if not character(n):
                    continue
                start, stop = positions[n % m:n % m + 2]
                if start == stop:
                    continue
                left, right = [[((n*z+a)/m).cot_pi() for a in range(m)]
                               for z in (tau, sigma)]
                terms = sum(left[l]*right[h] for l, h in zip(*rows[1:, start:stop]))
                total += factor*character(n)*(terms.real+int(stop-start))/(2*n*m*m)
        require(12 < total*pi*pi < 18, ("small conductor", Q, total))
        print("Q", Q, "truncated mean", total*pi*pi, flush=True)
    b = (-arb("0.45")).exp()
    tail = sum(4*b**j/(j*(1-b**j)**2) for j in range(1, 101))
    tail += 4*b**101/((1-b)**3)
    require(16*pi**2*tail/3 < 1250 and
            4*pi*psi/3 * 2*pi/arb(11).sqrt() < 15, "tails")


def majorant(m, indices, n, a, b):
    """Return centered representatives and upper bounds in millionths."""
    raw = indices*100000 + a*n
    offset = (raw+50000*m)//(100000*m)
    dist = np.maximum(0, abs(raw-100000*m*offset)-n)
    square = dist**2 + (b*n)**2
    z = np.sqrt(square).astype(np.int64)
    require(np.all((z > 0) & (z*z <= square) & (square < (z+1)**2)), "isqrt")
    bound = (10**11+z-1)//z + (22*10**6+21*m-1)//(21*m)
    return indices-m*offset, bound


def budget(m):
    tau, sigma, _ = periods()
    for z, a, b in ((tau, 15080, 10559), (sigma, 47571, 7205)):
        require(abs(z.real*100000-a)<1 and z.imag*100000>b, "periods")
    central = acb(0)
    cost = arb(0)
    count = 0
    sums = [0]*4
    for n, l, h in fibers(m):
        take = (n % 11 != 0)
        n, l, h = n[take], l[take], h[take]
        _, dl, dh = derivatives(n, l, h)
        a, b = np.gcd(dl, 27), np.gcd(dh, 27)
        L, x = majorant(m, l, n, 15080, 10559)
        H, y = majorant(m, h, n, 47571, 7205)
        unit = (n<100) & (abs(L)<100) & (abs(H)<100) & (abs(norm(n,L,H))==1)
        for i in np.flatnonzero(unit):
            N = int(n[i])
            z, w = int(L[i])+N*tau, int(H[i])+N*sigma
            require(max(abs(z), abs(w)) < 160, "central")
            central += character(N)/(N*z*w)
            e, f = (4*abs(t)/(3*m)**2 for t in (z, w))
            cost += (e/abs(w)+f/abs(z)+e*f)/N
            count += 1
        if m == 729:
            A, B, AB = 4, 4, 16
        else:
            def single(v):
                return np.select([v == 1, v == 3, v == 9], [10, 12, 14], default=61)
            A, B = single(a), single(b)
            t = np.ceil(np.sqrt(a*b)).astype(np.int64)
            require(np.all(t*t >= a*b), "double")
            AB = np.where((a == 27) | (b == 27), 61**2, 40*t)
        for k, (num, den) in enumerate((
                (x*y*(~unit), n),
                (10**6*(x*B+y*A), n*m),
                (10**12*AB, n*m*m),
                (10**12*10, n*m*m))):
            terms = (num+den-1)//den
            require(np.all(terms >= 0), "negative summand")
            # Sum short groups to keep the accumulators below 2^63.
            sums[k] += sum(int(terms[start:start+20000].sum())
                           for start in range(0, len(n), 20000))
    require(count == 33 and central.real-cost > arb("15.85"), "central lower bound")
    ceilings = (290, 209, 27, 17) if m == 729 else (124, 305, 372, 7)
    require(all(x < y*10**10 for x, y in zip(sums, ceilings)), ("error table", m, sums))
    print("PASS m", m, "central", count, central.real, "cost", cost, "budgets", sums)


def blocks():
    # The complete fiber at 27. Each point has (s/27)^2 lifts.
    histogram = {}
    for n, l, h in product(range(27), repeat=3):
        if norm(n, l, h) % 27 in (1, 26):
            pair = tuple(gcd(t, 27) for t in derivatives(n, l, h)[1:])
            histogram[pair] = histogram.get(pair, 0)+1
    require(sum(histogram.values()) == 16*81, "smooth count")

    def block(j):
        total = 0
        for (a, b), multiplicity in histogram.items():
            B = 61+5*j
            if a == 27 or b == 27:
                double = B**2
            else:
                double = 40*(1+isqrt(a*b-1))
            table = {1: 10, 3: 12, 9: 14, 27: B}
            total += multiplicity*(165 + 11*table[b] + 15*table[a] + double + 10)
        return total

    # Quadratic interpolation in the binomial basis. Geometric sums at 1/3.
    a, b, c = block(0), block(1), block(2)
    s = 2*(12*a+6*(b-a)+3*(c-2*b+a))
    bound = Fraction(s, 8*27**2*2187)
    require(bound < 3, ("large n", bound))
    require(Fraction(32*(165+11*4+15*4+16+10), 9*729) < 2, "short level")
    print("PASS large-n bound", bound)


if __name__ == "__main__":
    ctx.prec = 128
    first_coefficient()
    blocks()
    direct()
    budget(729)
    budget(2187)
