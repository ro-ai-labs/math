"""Exact square-root signs and complex ball checks for the conductor edge at -31.

Use python3 -B verify_wall_units.py [--full] with python-flint 0.9.0.
The signs use exact Bernoulli corrections at 13 and 17. The complex
series uses neither smoothing nor stored gamma values or logarithms.
"""

import argparse
from itertools import product
from math import gcd, prod

from flint import acb, arb, ctx

from verify_bernoulli_defect import (
    DELTA, EDGES, SQUARES, U, V, add, bin_sums, cross, dot, moments, norm,
    pull, scale, sub, triangle,
)
from verify_quartic_transfer import (
    cubic_roots_D31, decompress_T27_b27, eval_table, require,
)

NEGATIVE = {
    9: {2},
    27: {3, 6, 8},
    81: {1, 5, 8, 9, 10, 14, 15, 17, 18, 21, 26},
}


def base_corrections():
    """Compute signed and positive triangle coefficients directly at R=1."""
    A, B = (-1, -2, 1), (0, -1, -2)

    def beta(rows, signed=False):
        sums = [0]*13
        for h in range(1, 11) if signed else SQUARES:
            sign = 1 if h in SQUARES else -1
            moments(sums, *(sign*(2*(h*dot(row, DELTA) % 11)-11) for row in rows))
        return triangle(rows, sums, 11)

    c = sub(beta((A, B, U), True), beta((B, U, V), True))
    require(scale(1452, c) == (722, -49, 107), "base wall coefficient")
    for p, denom, numerator, signed_turns in (
            (13, 18876, (1480, 343, -749), -9),
            (17, 12342, (-1799, 196, -428), -3)):
        a, b, _, chi = EDGES[p]
        k = sub(beta((a, U, V)), beta((a, b, V)))
        require(scale(denom, k) == numerator, "base bridge")
        d = sub(scale(chi, c), scale(p, add(c, scale(2, k))))
        require(d == (signed_turns, 0, 0), ("base sign", p))
    print("PASS exact base signs at 13 and 17.")


def winding():
    """Compute each third finite difference inverse in the four bottom cones."""
    A, B = (-1, -2, 1), (0, -1, -2)
    periods = []
    for i, rho in enumerate(((1, 1, 0), (2, -1, 1))):
        C, D = pull(A, rho), pull(B, rho)
        triples = [(A, B, C), (B, C, D)] if i == 0 else [(A, B, D), (A, C, D)]
        for a, b, c in triples:
            det = dot(a, cross(b, c))
            require(det in (-11, -33), "bottom orientation")
            rays = []
            for v in (cross(b, c), cross(c, a), cross(a, b)):
                rays.append(tuple(-x//gcd(*v) for x in v))
            index, rem = divmod(abs(dot(rays[0], cross(*rays[1:]))), 121)
            require(rem == 0 and index in (1, 3), "divided ray index")
            steps = [v[2] % 11 for v in rays]
            f = [0]+[1 if h in SQUARES else -1 for h in range(1, 11)]
            for v, h in zip(rays, steps):
                require(h and all((x-h*y) % 11 == 0 for x, y in zip(v, DELTA)),
                        "ray reduction")
                w = [0]*11
                for j in range(10):
                    w[(j+1)*h % 11] = w[j*h % 11]-f[j*h % 11]
                require(sum(w) % 11 == 0 and w[-h] == f[-h], "integer primitive")
                f = [x-sum(w)//11 for x in w]
            residues = []
            for u in product(range(index), repeat=3):
                # The box points have denominator dividing the index
                # in the basis of divided rays. Test 11*x in L first.
                v = add(*(scale(t, r) for t, r in zip(u, rays)))
                if any(x % index for x in v):
                    continue
                t = (v[2]//index) % 11
                if all((x//index-t*y) % 11 == 0 for x, y in zip(v, DELTA)):
                    residues.append(t)
            require(len(residues) == index, "box count")
            periods.append(-sum(f[t] for t in residues))
    require(periods == [0, -1, 1, 1], "winding table")
    print("PASS exact bottom triangles", periods)


def wall_corrections(R, labels):
    """Sum both wall conventions in the two unimodular triangles."""
    m, q = R//3, 11*R
    A, B = (-1, -2, 1), (0, -1, -2)
    left = [[0]*13 for _ in range(m)]
    right = [[0]*13 for _ in range(m)]
    counts = [0]*m
    for i, j, k in product(range(R), repeat=3):
        idx = labels.get(11*norm((i, j, k)) % R)
        if idx is None:
            continue
        counts[idx] += len(SQUARES)
        for h in SQUARES:
            x, y, z = 11*i+5*h*R, 11*j-2*h*R, 11*k+h*R
            a, b = 2*((-x-2*y+z) % q)-q, 2*((-y-2*z) % q)-q
            u, v = 2*(-z % q)-q, 2*(-x % q)-q
            # Only A and B can hit a wall. Switch both zero residues
            # from the left endpoint to the right for the second sum.
            moments(left[idx], a, b, u)
            moments(right[idx], b, u, v)
            a, b = (q if a == -q else a), (q if b == -q else b)
            moments(left[idx], a, b, u)
            moments(right[idx], b, u, v)
    require(counts == [80*m*m]*m, ("wall counts", R))
    return [sub(triangle((A, B, U), x, q), triangle((B, U, V), y, q))
            for x, y in zip(left, right)]


def square_root_signs(R):
    """Recover the signs at 13, normalize their product, then check both primes."""
    m = R//3
    table, labels = bin_sums(R)
    c = wall_corrections(R, labels)
    bits = [0]*m
    for p in (13, 17):
        shift, eps = labels[p % R], EDGES[p][-1]
        delta = [sub(scale(eps, c[(j+shift) % m]),
                     scale(p, add(c[j], scale(2, table[p][j]))))
                 for j in range(m)]
        require(all(y == z == 0 and x.denominator == 1 for x, y, z in delta),
                ("integral sign exponents", R, p))
        if p == 13:
            require(gcd(shift, m) == 1, ("cyclic shift", R))
            for i in range(m-1):
                j = i*shift % m
                bits[(j+shift) % m] = (bits[j]+int(delta[j][0])) % 2
            if sum(bits) % 2 == 0:
                bits = [1-b for b in bits]
        for j, (d, _, _) in enumerate(delta):
            require((bits[j]+bits[(j+shift) % m]+int(d)) % 2 == 0,
                    ("sign equation", R, p, j))
    require({j for j, b in enumerate(bits) if b} == NEGATIVE[R],
            ("negative indices", R, bits))
    return [(-1)**b for b in bits]


def norm_bins(R, m):
    """For each monomial exponent (a,b), group its w terms by norm."""
    labels = {sign*pow(2, j, R) % R: j for j in range(m) for sign in (-1, 1)}
    require(len(labels) == (1 if R == 1 else 2*m), "norm labels")
    count = [0]*m
    for a in range(R):
        for b in range(R):
            groups = [[] for _ in range(m)]
            for w in range(R):
                # y = a + (2-theta)b + Delta*w in the power basis.
                x, z = a+2*b+5*w, -b-2*w
                # Multiplication by x + z*theta + w*theta^2.
                n = (x*((x-w)**2-z*(w-z)) - w*(z*(x-w)-w*(w-z))
                     + z*(z*z-w*(x-w)))
                if R > 1 and n % 3 == 0:
                    continue
                j = labels[11*n % R]
                count[j] += 1
                groups[j].append(w)
            yield a, b, [(j, ws) for j, ws in enumerate(groups) if ws]
    require(count == [1 if R == 1 else 16*m*m]*m, ("bin sizes", count))


def logarithms(t, R):
    m = max(1, R//3)
    tau, sigma = (2+t)/11, (4-t*t)/11
    # Pair y and -y. The numerator becomes two half-open rectangles:
    # 1<=a<=R, 0<=b<R and 0<=a<R, 1<=b<=R.
    # Reduce a,b modulo R, retaining every endpoint with its own weight.
    length = 300*R
    u, v = [(2*x/R).exp_pi_i() for x in (tau, sigma)]
    rho = (-arb(1)/(3*R)).exp()
    require(max(abs(u), abs(v)) < rho and rho**R < arb(3)/4, "decay")
    U = [u**j for j in range(length+1)]
    V = [v**j for j in range(length+1)]
    # Only d(a+b) <= length is needed, including on the axes.
    # Precompute the signed multiplier together with the common denominator.
    factors = [None]
    for d in range(1, length+1):
        chi = {0: 0, 1: 1, 10: -1}[pow(d, 5, 11)]
        if d*R <= length:
            q, r = U[d*R], V[d*R]
        else:
            q, r = u**(d*R), v**(d*R)
        factors.append(chi/(d*(1-q)*(1-r)) if chi else None)

    sums = [acb(0) for _ in range(m)]
    for a, b, groups in norm_bins(R, m):
        # The w dependence is exp(2*pi*i*d*w/R). Collect d modulo R,
        # negating the index for the negative exponent in the forward DFT.
        coeffs = [acb(0) for _ in range(R)]
        terms = [(a, b)] if a and b else [(a or R, b), (a, b or R)]
        for i, j in terms:
            for d in range(1, length//(i+j)+1):
                if factors[d] is None:
                    continue
                coeff = U[d*i]*V[d*j]*factors[d]
                if a and b:
                    coeff *= 2
                coeffs[-d % R] += coeff
        values = acb.dft(coeffs)
        for k, ws in groups:
            sums[k] += sum((values[w] for w in ws), acb(0))

    # For each of the two monomials per y, the first discarded term
    # has modulus at most rho^(length+1) before the denominator.
    tail = 32*R**3*rho**(length+1)/(1-rho)
    require(tail < arb(1)/10**32, ("tail", R, tail))
    err = arb(0, tail)
    return [acb(0, -arb(11).sqrt())*(s+acb(err, err)) for s in sums]


def candidates(t, radical):
    T, b, _ = decompress_T27_b27()
    values = []
    for j in range(27):
        w = 2*(2*arb.pi()*pow(2, j, 81)/81).cos()
        values.append(-(eval_table(T, t, w)+eval_table(b, t, w)*radical)/2)
    return values


def angular_bounds(t, R, logs):
    """Enclose |Z_lambda(1)| using Theorem 4, independently of ideal cutoffs."""
    m = R//3
    labels = {s*pow(2, j, R) % R: j for j in range(m) for s in (-1, 1)}
    steps = [0]*m
    for w in labels:
        value = 1+sum(1 if h in SQUARES else -1
                      for h in range(1, 11) if h*R+11*w > 11*R)
        steps[labels[(11*w)**3 % R]] += value
    if R >= 27:
        pair = tuple(steps[labels[(11*v)**3 % R]] for v in (1, 1+m//3))
        require(pair == {27: (0, -2), 81: (2, -2)}[R], "step pair")
    angles = [z.imag-2*t.arg()*d/3 for z, d in zip(logs, steps)]
    bounds = []
    for k in range(m):
        if k % 3:
            z = sum((acb(2*k*j)/m).exp_pi_i()*a for j, a in enumerate(angles))
            value = abs(z)*2*arb.pi()**2/arb(341*R**3).sqrt()
            require(148 < 100*value < 348, ("angular value", R, k, value))
            bounds.append(value)
    require(len(bounds) == 2*m//3, "primitive count")
    print(f"PASS R={R}, 1.48 < |Z(1)| < 3.48 for {len(bounds)} primitive twists.")


def residue_test():
    require(all(67 % d for d in range(2, 9)), "prime 67")
    roots = [x for x in range(67) if (x**3+x-1) % 67 == 0]
    require(roots == [4, 9, 54] and [pow(x, 22, 67) for x in roots] == [29, 1, 37],
            "noncube ratios at 67")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="include conductor 81")
    args = parser.parse_args()
    winding()
    base_corrections()
    residue_test()
    r, t, radical = cubic_roots_D31(140)
    require(r.lower()**3+r.lower() < 1 < r.upper()**3+r.upper(), "real bracket")
    u = (t+t*t+radical)/2
    require(abs(u) > 1, "signed base candidate")
    top = candidates(t, radical)
    require(abs(prod(top)-u**2) < arb(1)/10**40, "signed top candidate norm")
    prior = logarithms(t, 1)
    prior_signs = [-1]  # The first winding reverses the half-exponential.
    tol = arb(1)/10**30
    require(abs(prior[0].exp()/u-1) < tol, "base phase")
    print("PASS signed base value to 1e-30 and signed candidate norm to 1e-40.")
    for R in ([9, 27, 81] if args.full else [9, 27]):
        signs = square_root_signs(R)
        for j, sign in enumerate(prior_signs):
            require(prod(signs[j::len(prior_signs)]) == sign, ("sign norm", R, j))
        logs = logarithms(t, R)
        angular_bounds(t, R, logs)
        for j, log in enumerate(logs):
            predicted = prod(top[j::len(logs)])
            require(abs(log.exp()/predicted**2-1) < tol, ("complex value", R, j))
            require(abs(signs[j]*(log/2).exp()/predicted-1) < tol,
                    ("signed square root", R, j))
        if R == 9:
            require(abs(sum(logs)-4*prior[0]+acb(0, 2*arb.pi())) < tol,
                    "base winding -1")
            print("PASS base logarithm difference within 1e-30 of -2*pi*i.")
        else:
            for j, z in enumerate(prior):
                require(abs(sum(logs[j::len(prior)])-z) < tol, ("log norm", R, j))
        print(f"PASS R={R}, negative indices {sorted(NEGATIVE[R])}, "
              f"all {len(logs)} values, signed roots and norms to 1e-30.")
        prior, prior_signs = logs, signs
    print("These finite enclosures do not imply algebraicity.")


if __name__ == "__main__":
    main()
