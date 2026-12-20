"""Finite tests of the twisted ideal expansion at 9 and 27.

Run python3 -B verify_lambert_twists.py with python-flint 0.9.0.

The Fourier transform on the cubic ring is exact. The cotangent and
Lambert series have geometric error bounds. The separate ideal comparison
computes truncated sums. It leaves the omitted ideal tail unbounded.
"""
from collections import Counter
from math import gcd
from flint import acb, acb_mat, arb, ctx
from verify_lambert_ideals import (
    backward, character, coordinates, forward, generators, ideal_counts, norm,
    require, root,
)
from verify_wall_units import logarithms


def labels(R):
    m = R//3
    return {s*pow(2, j, R) % R: j for j in range(m) for s in (-1, 1)}


def norm_alpha(n, l, h):
    return norm(n+2*h, h-2*l, -l)


def spectrum(R, k, label):
    """Check all frequencies via an exact three-dimensional cyclic DFT.

    A word encodes nonnegative coefficients at R-th roots of unity.
    Base B=2^32 exceeds 4*R^6, so there is no carry throughout the DFT.
    Even the product with the conjugate has at most R^6 terms. After
    reducing differences modulo Phi_R the coefficients have absolute
    value <= 2*R^6. Each reduced polynomial evaluates strictly inside
    (-Phi_R(B), Phi_R(B)), and evaluation at B is zero only for the
    zero polynomial by the coefficient bound.
    """
    m = R//3
    bits = 32
    B = 1 << bits
    mask = B**R-1
    modulus = B**(2*m)+B**m+1
    require(B > 4*R**6, "packing base")
    powB = [B**j for j in range(R)]
    ids = range(R)

    def row_transform(row, sign):
        out = []
        for j in ids:
            acc = 0
            for i, x in enumerate(row):
                sh = sign*j*i % R
                acc += ((x << (bits*sh)) & mask) | (x >> (bits*(R-sh)))
            out.append(acc)
        return out

    def e(v, sign=1):
        return 0 if v % 3 == 0 else powB[sign*3*k*label[v % R] % R]

    table = []
    for a in ids:
        block = []
        for b in ids:
            row = [e(11*norm(a+2*b+5*w, -b-2*w, w)) for w in ids]
            block.append(row_transform(row, 1))  # +nw
        table.append([row_transform([row[n] for row in block], -1)
                      for n in ids])  # -hb
    gauss = sum(table[a][1][0] for a in ids)
    g = gauss % modulus
    require(g*sum(((gauss >> (bits*j)) & (B-1))*powB[-j % R]
                  for j in ids) % modulus == R**3, "Gauss modulus squared")
    # Trace(y/f'(theta)) is w. The residual factor of the unramified
    # quadratic local extension is positive at 9 and negative at 27.
    tau = sum(e(w)*powB[w] for w in ids)
    sign = {9: 1, 27: -1}[R]
    require((sign*e(11*31)*tau**3 - g) % modulus == 0,
            ("rational Gauss comparison", R, k))
    for n in ids:
        for h in ids:
            out = row_transform([table[a][n][h] for a in ids], -1)  # -la
            for l in ids:
                require((out[l]-g*e(norm_alpha(n, l, h), -1)) % modulus == 0,
                        ("norm transform", R, k, n, l, h))
    return [(gauss >> (bits*j)) & (B-1) for j in ids]


def steps(R, label):
    """Integer coefficients of c_psi in the basis psi(2)^j."""
    counts = [0]*(R//3)
    for w in range(R):
        if w % 3:
            d = sum(character(h)*(11*R-2*((h*R+11*w) % (11*R)))
                    for h in range(1, 11))
            value, rem = divmod(d, 22*R)
            require(rem == 0, "Lstep integrality")
            counts[label[(11*w)**3 % R]] += value
    require(counts == ([0]*3 if R == 9 else [-2, 0, 0, 0, 0, 0, 2, 0, 0]),
            ("step coefficients", R, counts))
    return counts


def ideal_blocks(r, t):
    """Group each norm cutoff by norm class mod 27, including rigorous
    unit-orbit error. Reuses the balanced generators of verify_lambert_ideals.
    """
    length, J = 20, 120
    tau, sigma = (2+t)/11, (4-t*t)/11
    rows = sorted(generators(r, length))
    counts = Counter(N for N, _ in rows)
    require(ideal_counts(length**3) == [counts[n] for n in range(length**3+1)],
            "Euler factors")
    y0, y1 = 11/((2+r)*(3*r*r+1)), 11/((2+t)*(3*t*t+1))
    require(y0*r > 1 and y0 < 2 and abs(y1) > 1 and abs(y1)*abs(t) < 2, "balance")
    for w, w0 in ((tau, (2+r)/11), (sigma, (4-r*r)/11)):
        a, b = abs(w-w0), 2*w.imag
        require(8*(a-2*b*(r/abs(t))**8) > 1 and 8*(b-2*a*(r/abs(t))**8) > 1,
                "orbit tails")
    tail = 128*r**(J+1)/(1-r)
    err = arb(0, tail)
    root31 = arb(31).sqrt()

    def K(v):
        n, l, h = coordinates(v)
        return 1/(n*(l+n*tau)*(h+n*sigma))

    grouped = {X: [acb(0) for _ in range(27)] for X in (1000, 8000)}
    for N, v in rows:
        eta = character(coordinates(v)[0])
        if N % 3 == 0 or not eta:
            continue
        a, b = v, v
        orbit = K(v)
        for _ in range(J):
            a, b = forward(a), backward(b)
            orbit += K(a)+K(b)
        require(abs(orbit.imag+root31/(2*N)) < tail, "telescoping component")
        # eta * (1-2i W)/N.
        value = eta*acb(arb(1)/N, 2*(orbit.real+err)/root31)
        for X, row in grouped.items():
            if N <= X:
                row[N%27] += value
    print("PASS ideal orbits, including |j|>120 error,", len(rows), "ideals checked.")
    return grouped


def cotangent_blocks(t, R):
    """Compute sum_{n=t mod R} chi(n)/n * (cot*cot+1) independently of
    the Lambert rectangle code. The constant term is handled separately.
    """
    K = 160*R
    tau, sigma = (2+t)/11, (4-t*t)/11
    b = (-arb(2)/(5*R)).exp()
    require(max(abs((2*w/R).exp_pi_i()) for w in (tau, sigma)) < b, "cotangent decay")
    tail = (arb(11*R**3).sqrt()/2 * 4*b**(K+1)/
            ((1-b**(K+1))**2*(1-b)*(K+1)))
    require(tail < arb(10)**-25, "cotangent tail")
    blocks = []
    for a in range(R):
        ns = [n for n in range(a or R, K+1, R) if character(n)]
        weights = [arb(character(n))/n for n in ns]
        left = acb_mat([[weight*((n*tau+l)/R).cot_pi() for l in range(R)]
                        for n, weight in zip(ns, weights)])
        right = acb_mat([[((n*sigma+h)/R).cot_pi() for h in range(R)] for n in ns])
        vals = left.transpose()*right
        c = sum(weights)
        coeffs = [acb(0) for _ in range(R)]
        counts = [0]*R
        for l in range(R):
            for h in range(R):
                u = norm_alpha(a, l, h) % R
                coeffs[u] += vals[l, h]+c
                counts[u] += 1
        blocks.append((counts, coeffs))
    return blocks, tail


def check_layer(t, R, grouped):
    m = R//3
    label = labels(R)
    logs = logarithms(t, R)
    step = steps(R, label)
    blocks, cot_tail = cotangent_blocks(t, R)
    roots = [(acb(2*j)/R).exp_pi_i() for j in range(R)]
    pi = arb.pi()
    prec = arb(10)**-55
    I = acb(0, 1)
    paired = {}
    for k in range(1, m):
        if gcd(k, m) != 1:
            continue
        spectrum_coeffs = spectrum(R, k, label)
        G = sum(a*b for a, b in zip(spectrum_coeffs, roots))
        psi = [roots[(3*k*j) % R] for j in range(m)]
        bar = [acb(0) if u%3 == 0 else psi[(-label[u]) % m] for u in range(R)]
        D = sum(p*z for p, z in zip(psi, logs))
        c = sum(p*z for p, z in zip(psi, step))
        require(abs(abs(G)**2-R**3) < prec, "Gauss ball")
        # n-dependent limiting term of the repeated cotangent kernel.
        means = [G*sum(z*a for z, a in zip(bar, counts))/R**2
                 for counts, _ in blocks]
        # n and -n give equal means. Pair cotangents at period 11R.
        C = pi/(22*R)*sum(character(n)*means[n%R]*(arb(n)/(11*R)).cot_pi()
                          for n in range(1, 11*R))
        require(abs(C-pi*c/arb(11).sqrt()) < prec, ("step sign", R, k))
        osc = G*sum(sum(z*a for z, a in zip(bar, coeffs)) for _, coeffs in blocks)/R**2
        value = I*arb(11).sqrt()*osc/2
        require(abs(D-value)+cot_tail < arb(10)**-24, ("cotangent expansion", R, k))
        const = 2*I*t.arg()*c/3
        residuals = []
        last_L = acb(0)
        for X, row in grouped.items():
            ideal = G*arb(341).sqrt()/(4*pi**2)*sum(
                bar[u%R]*z for u, z in enumerate(row))
            residuals.append(abs(ideal+const-D))
            last_L = arb(341).sqrt()/(4*pi**2)*sum(
                bar[u%R]*z.real for u, z in enumerate(row))
        require(residuals[-1] < residuals[0] and 1000*residuals[-1] > 135*abs(G)
                and 1000*residuals[-1] < 191*abs(G), ("norm comparisons", R, k))
        paired[k] = (D/G, last_L)
        print("R", R, "k", k, "  c =", c.str(7), " G =", G.str(8))
        print("D =", D.str(9), " |D_X-D| at 1000,8000:", *(z.str(7) for z in residuals),
              " normalized at 8000:", (residuals[-1]/abs(G)).str(7))
    for k in range(1, m//2+1):
        if k not in paired:
            continue
        x, y = paired[k]
        other = paired[-k % m][0].conjugate()
        distance = abs((x+other)/2-y)
        require(10000*distance < 15, ("paired metric comparison", R, k))
        print("  k", k, "  conjugate-pair metric residual at 8000", distance.str(10))
    print("PASS exact norm transform, Gauss comparison, step and cotangent test", R)


def main():
    ctx.prec = 320
    r = root()
    t = acb(-r/2, (1+3*r*r/4).sqrt())
    grouped = ideal_blocks(r, t)
    for R in (9, 27):
        check_layer(t, R, grouped)
    print("PASS finite ideal comparisons with orbit tails. No bound on omitted ideals.")


if __name__ == "__main__":
    main()
