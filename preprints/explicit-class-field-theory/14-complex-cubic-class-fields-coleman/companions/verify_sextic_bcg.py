#!/usr/bin/env python3
"""Direct ball check for the six discriminant -23 classes at modulus 7*19.

Run with python3 -BO verify_sextic_bcg.py and python-flint 0.9.0.
The default checks ideals of norms 5 and 23 (both primes at 23).
Option --quick restricts the check to norm 5. No stored values are read.
"""

import argparse
from flint import acb, arb, ctx


def require(test, label):
    if not test:
        raise ArithmeticError(label)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def mv(M, v):
    return tuple(dot(row, v) for row in M)


def mm(M, N):
    return tuple(tuple(dot(row, col) for col in zip(*N)) for row in M)


def det(M):
    (a, b, c), (d, e, f), (g, h, i) = M
    return a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)


I = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
X = ((-13, 3, -1), (-57, 13, -4), (-19, 4, 0))  # beta in (1,T,S)
L = ((1, -1, 0), (19, -8, 1), (0, -1, 0))  # lambda = beta^-9
A = ((0, -1, 0), (0, 0, 1), (1, 0, 0))  # dual rows to -T,S,1
CASES = (
    (5, 2, (2, -1, 0)),
    (23, 3, (3, -1, 0)),
    (23, 10, (-1, 0, 3)),
)
LABELS = tuple((k, j) for k in (1, 2, 3) for j in (1, -1))


def action(coeff):
    matrices = (I, X, mm(X, X))
    return tuple(tuple(dot(coeff, (R[i][j] for R in matrices)) for j in range(3))
                 for i in range(3))


def embedding():
    r = arb(4) / 3
    for _ in range(7):
        r -= (r**3 - r - 1) / (3*r**2 - 1)
    r += arb(0, abs(r**3 - r - 1))
    require(1 < r.lower() and r.lower()**3 - r.lower() < 1 < r.upper()**3 - r.upper(),
            "real root bracket")
    beta = acb(-r / 2, -(1 / r - r**2 / 4).sqrt())
    lam = beta**(-9)
    T, S = (lam - 1) / 19, (1 - 1 / lam) / 19
    require(T.imag > S.imag > 0, "upper periods")
    require(mm(X, mm(X, X)) == action((1, 1, 0)), "beta^3 = beta+1")
    require(action((-3, 1, 1)) == L, "lambda = beta^2+beta-3")
    vals = (acb(1), T, S)
    for col, value in zip(zip(*X), vals):
        require((dot(col, vals) - beta * value).contains(0), "period coordinates")
    return r, T, S


def scaled_edge(p, t, coeff):
    """For b of norm p and beta=t mod b, find dual rows to the transported basis."""
    require((t**3 - t - 1) % p == 0 and dot(coeff, (1, t, t*t)) % p == 0, "residue root")
    B = action(coeff)
    require(det(B) == p, "positive generator of prime ideal")
    # The dual columns to A o b, (gA) o b in M are
    # (i-T)/b, (l+S)/b, p/b, for i=T mod b and l=-S mod b.
    i = (t*t + t - 4) * pow(19, -1, p) % p
    l = (1 + 4*t + 3*t*t) * pow(19, -1, p) % p
    c, d, z = mm(A, B)
    num = tuple(x - i*y - l*w for x, y, w in zip(z, c, d))
    require(all(x % p == 0 for x in num), "integral third coordinate")
    dual = (c, d, tuple(x // p for x in num))
    require(det(dual) == -1, "positive unimodular basis in the oriented lattice")
    return B, dual, i, l


def strip_argument(rows, v, t, s):
    """The input vector v represents a shift with denominator 133."""
    x, y, z = (x % 133 for x in mv(rows, v))
    require(0 < x < 133 and 0 < y < 133, "no wall on either edge")
    return ((133 - x)*t + y*s + z) / 133


def exponential(z):
    return (2*z).exp_pi_i()


def gamma_logs(t, s, args, p):
    """Product-branch log Gamma, all arguments in the open strip.

    The retained sum has N=13000*p terms. For all arguments both
    numerator bases have modulus below rho=exp(-0.009/p). The two
    denominator bases have modulus below eta=exp(-0.004/p). Hence
    the omitted absolute tail is bounded by the geometric estimate
    below, with the denominator evaluated at N+1.
    """
    N = 13000 * p
    rho = (-arb(9) / (1000*p)).exp()
    eta = (-arb(4) / (1000*p)).exp()
    q, r = exponential(t), exponential(s)
    require(abs(q) < eta and abs(r) < eta, "denominator bases")
    pos = [exponential(z) for z in args]
    neg = [exponential(t + s - z) for z in args]
    require(all(abs(y) < rho for y in pos + neg), "numerator bases and open strip")
    err = 2*rho**(N + 1) / ((N + 1)*(1 - rho)*(1 - eta**(N + 1))**2)
    require(err < arb("1e-51"), "absolute log tail")
    total = [acb(0) for _ in args]
    indices = range(len(args))
    # Restart powers frequently to avoid interval wrapping.
    for begin in range(1, N + 1, 32):
        qn, rn = q**begin, r**begin
        x, y = [z**begin for z in pos], [z**begin for z in neg]
        for n in range(begin, min(begin + 32, N + 1)):
            factor = 1 / (n * (1 - qn) * (1 - rn))
            for h in indices:
                total[h] += (x[h] - y[h]) * factor
                x[h] *= pos[h]
                y[h] *= neg[h]
            qn *= q
            rn *= r
    return [v + acb(arb(0, err), arb(0, err)) for v in total]


def check_case(T, S, p, t, coeff):
    B, dual, i, l = scaled_edge(p, t, coeff)
    bt, bs = (T - i) / p, (S + l) / p
    b7 = dot(coeff, (1, 5, 25)) % 7
    b19 = dot(coeff, (1, 6, 36)) % 19
    U = (4 + T + S) / 7
    small_args, large_args = [], []
    for k, j in LABELS:
        # w=kU+j/19 and lambda*w, using the full lattice matrix
        # rather than reducing lambda to its local labels.
        w = (76*k + 7*j, 19*k, 19*k)
        for v in (w, mv(L, w)):
            small_args.append(strip_argument(A, mv(B, v), T, S))
            large_args.append(strip_argument(dual, v, bt, bs))

    # Independent evaluation of Z(k,j) from the two basic gamma
    # arguments. No orbit law or product identity for W is used.
    def targets(k, j):
        k = min(k % 7, -k % 7)
        require(k in (1, 2, 3) and j % 19, "unit labels")
        small_args.extend((k*U + arb(j)/19, k*U - arb(j)/19))

    for k, j in LABELS:
        targets(k, j)
        targets(b7*k, b19*j)
    small = gamma_logs(T, S, small_args, 1)
    large = gamma_logs(bt, bs, large_args, p)
    turn = acb(0, 2*arb.pi())

    def log_z(index, k, j):
        k = min(k % 7, -k % 7)
        qkj = (7*j**3 + (0, 18, 2, 13)[k]*j) % 19
        return small[index] - small[index+1] - turn*qkj/19

    windings = []
    for h, (k, j) in enumerate(LABELS):
        # E = -log Gamma. This is the unsquared, smoothed product.
        raw = sum(p*large[z] - small[z] for z in (2*h, 2*h + 1))
        m = 2*len(LABELS) + 4*h
        expected = p*log_z(m, k, j) - log_z(m + 2, b7*k, b19*j)
        error = abs(raw.exp() / expected.exp() - 1)
        require(error < arb("1e-40"), ("relative error", p, t, k, j, error))
        winding = (raw - expected) / turn
        nearest = (winding.real + arb(1)/2).floor().unique_fmpz()
        require(nearest is not None and abs(winding - nearest) < arb("1e-40"),
                ("logarithm winding", p, t, k, j, winding))
        windings.append(int(nearest))
    print(f"p={p}, beta mod ideal={t}, b={coeff}, shifts=({i},{l}), "
          f"(b7,b19)=({b7},{b19}), windings={windings}", flush=True)
    print("  All six unsquared product ratios differ from 1 by less than 1e-40.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--quick", action="store_true", help="only the norm-five ideal")
    args = parser.parse_args()
    ctx.prec = 256
    r, T, S = embedding()
    classes = {(k, j) for k in range(1, 7) for j in range(1, 19)}
    orbits = [{(k * pow(5, n, 7) % 7, j * pow(6, n, 19) % 19)
               for n in range(18)} for k, j in LABELS]
    require(all(len(s) == 18 for s in orbits) and set.union(*orbits) == classes,
            "six distinct unit orbits")
    for p, t, coeff in CASES[:1] if args.quick else CASES:
        require(dot(coeff, (1, r, r*r)) > 0, "positive generator")
        check_case(T, S, p, t, coeff)


if __name__ == "__main__":
    main()
