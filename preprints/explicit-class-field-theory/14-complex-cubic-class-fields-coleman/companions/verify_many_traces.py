"""Direct fourth traces from gamma series for unequal lists in ranks 3 to 7.

Requires python-flint 0.9.0. Use --five to include all fifth-period labels.
"""
from math import ceil, log, prod
import sys

from flint import acb, acb_poly, arb, ctx

from verify_cyclic_trace import e, powers, require

J = range(19)
LISTS = [
    ((0, 0, 0), (-1, -7, -11)),
    ((1, 1, 2, 15), (0, 0, -7, -12)),
    ((1, 1, 1, 2, 14), (0, 0, 0, -4, -15)),
    ((1, 1, 1, 1, 2, 13), (0, 0, -7, -7, -12, -12)),
    ((1, 1, 1, 1, 1, 2, 12), (0, 0, 0, 0, -4, -4, -11)),
]


def gamma_rows(P, a, T, S, zeta):
    # k indexes shifts with coordinates k*(1,1-a,1-1/a)/P in (1,T,S).
    # At zero the two extra rows are indexed by 0 (lower) and P (upper).
    b = pow(a, -1, P)
    points = {k: (k+((1-a)*k % P)*T+((1-b)*k % P)*S)/P for k in range(1, P)}
    points[0], points[P] = S, T
    t, s = abs(e(T)), abs(e(S))
    lengths = {}
    tolerance = arb("1e-49")
    for k, z in points.items():
        rho = abs(e(z)).upper()
        require(0 < rho < 1, "strip")
        N = ceil(-130/log(float(rho)))
        tail = rho**(N+1)/((N+1)*(1-rho)*(1-t)*(1-s))
        require(tail < tolerance, ("tail", k, N))
        lengths[k] = N
    N = max(lengths.values())
    den = [1/(n*(1-x)*(1-y)) for n, (x, y) in
           enumerate(zip(powers(T, N), powers(S, N)), 1)]
    pad = acb(arb(0, tolerance), arb(0, tolerance))
    F = {}
    for k, z in points.items():
        row = [acb(0) for _ in J]
        for n, term in enumerate(powers(z, lengths[k]), 1):
            row[n % 19] += term*den[n-1]
        F[k] = [sum(row[l]*zeta[j*l % 19] for l in J)+pad for j in J]
    return [[(F[k][j]-F[P-k][-j]).exp() for j in J] for k in range(P+1)]


def collect(P, a, n, T, S, zeta):
    require((a**3+7*a**2+12*a-1) % P == sum(a**j for j in range(n)) % P == 0,
            "eigenvector")
    gamma = gamma_rows(P, a, T, S, zeta)
    rows = []
    seen = set()
    for k in range(1, P):
        if k in seen:
            continue
        orbit = [k*a**j % P for j in range(n)]
        seen.update(orbit)
        rows.append((len(set(orbit)), [prod(gamma[h][t] for h in orbit) for t in J]))
    print("Period", n, "labels", P*19, "nonconstant orbits", len(rows), flush=True)
    return rows, gamma[0], gamma[P]


def direct(A, C, lam, zeta, data):
    # Signs as in G(z) = product Gamma(z+ma)/Gamma(z-pa).
    def value(row, j):
        return prod(row[(j+m) % 19]/row[(j-p) % 19] for m, p in zip(A, C))

    alpha = zeta[13*sum(m**3+p**3 for m, p in zip(A, C)) % 19]
    traces = [[] for h in J]
    for n, (rows, lower, upper) in enumerate(data, 1):
        coefficients = []
        for j in J:
            side = upper if -j % 19 in {m % 19 for m in A} else lower
            coeff = value(side, j)**n + sum(d*value(row, j) for d, row in rows)
            coefficients.append(coeff/((lam**n-1)*alpha**n))
        for h in range(1, 19):
            traces[h].append(sum(coefficients[j]*zeta[n*j*h % 19] for j in J))
    return traces

def newton(trace):
    # Ascending coefficients of det(1-tB).
    out = [acb(1)]
    for j in range(1, len(trace)+1):
        out.append(-sum(trace[k]*out[j-k-1] for k in range(j))/j)
    return out


def main():
    ctx.prec = 280
    beta, = [b for b in acb_poly([-1, -1, 0, 1]).roots(tol=arb("1e-74")) if b.imag < 0]
    lam = beta**2+beta-3
    T = (lam-1)/19
    S = T/lam
    zeta = [e(arb(j)/19) for j in J]
    X, = [z for z in acb_poly([lam, 1+2*beta-2*beta**2, 1]).roots(tol=arb("1e-74"))
          if abs(z**2/lam) > 1]
    units = [acb(1) if j == 0 else (1/X if pow(j, 9, 19) == 1 else X/lam) for j in J]
    labels = [(1, 0), (7, 6), (109, 45), (1295, 993)]
    if "--five" in sys.argv:
        labels.append((16531, 11355))
    data = [collect(P, a, n, T, S, zeta) for n, (P, a) in enumerate(labels, 1)]
    for A, C in LISTS:
        r = len(A)
        require(len(C) == r and sum(A) % 19 == sum(C) % 19 == 0, "linear")
        require(sum(x*x for x in A) % 19 == sum(x*x for x in C) % 19, "quadratic")
        require(all((m+p) % 19 for m in A for p in C), "no cancellation")
        f = direct(A, C, lam, zeta, data)
        g = direct(tuple(-m for m in A), tuple(-p for p in C), lam, zeta, data)
        det = lam**(-(r*(r+1)//2))/prod(units[(-m-p) % 19] for m in A for p in C)
        peak = arb(0)
        for h in range(1, 19):
            u, v = newton(f[h]), newton(g[h])
            for i in range(len(data)+1):
                if 0 <= r-i <= len(data):
                    target = (-1)**r * det * lam**i * v[i]
                elif r < i:
                    target = acb(0)
                else:
                    continue
                actual = u[r-i] if r >= i else u[i]
                error = abs(target-actual)
                require(target.overlaps(actual) and error < arb("1e-28"), (r, h, i, error))
                peak = max(peak, error.upper())
        print("PASS rank", r, "all 18 characters, error below", peak.str(6))


if __name__ == "__main__":
    main()
