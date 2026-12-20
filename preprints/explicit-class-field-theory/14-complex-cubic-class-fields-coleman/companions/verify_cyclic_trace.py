"""Acb check of the cubic trace over all 2071 labels and all 60 lists.

Run with python3 -BO verify_cyclic_trace.py and python-flint 0.9.0.
No data from the second trace or the algebraic unit identities are used.
"""
from itertools import combinations_with_replacement
from math import ceil, log, prod

from flint import acb, acb_poly, arb, ctx


def require(test, detail):
    if not test:
        raise ArithmeticError(detail)


def e(z):
    return (2*acb(z)).exp_pi_i()


Q, P, ALPHA = 19, 109, 45
J = range(Q)
K = range(P)
ORDER = Q*P


def theta(k):
    return (1-ALPHA)*k % P


def orbit(k):
    return (k, ALPHA*k % P, ALPHA**2*k % P)


def verify_coordinates():
    # The undisplaced conditions are C X = 0 modulo 1 with cyclic shift R
    # and C = R^2 + 7R + 12 - R^(-1) = 12 + 7R for n = 3.
    require(12**3+7**3 == ORDER and pow(ALPHA, 3, P) == 1, "order")
    seen = set()
    for k in K:
        for j in J:
            X = [Q*h+P*j for h in orbit(k)]  # denominator 2071
            t = [Q*theta(h) for h in orbit(k)]
            require(all(0 < s < ORDER for s in t) if k else t == [0]*3, "walls")
            seen.add(tuple(x % ORDER for x in X))
            exponent = 0
            for i in range(3):
                l = (i+1) % 3
                b = X[i]-X[l]-t[i]
                d = 19*X[i]-8*t[i]-t[i-1]-t[l]
                require(b % ORDER == d % ORDER == 0, "lattice incidence")
                exponent += (-10*b+d)//ORDER
            require((exponent-3*j) % Q == 0, "kernel phase")
    require(len(seen) == ORDER, "distinct labels")


def powers(z, count):
    # Periodic restarts limit interval growth in successive multiplications.
    base = power = e(z)
    for n in range(1, count+1):
        yield power
        power = power*base if n % 32 else e((n+1)*z)


def gamma_table(T, S, zeta):
    # Sum F(z) = sum e(nz)/(n(1-e(nT))(1-e(nS))) by n modulo 19.
    # log Gamma(z) = F(z)-F(T+S-z) in the open strip.
    points = {k: (k+theta(k)*T+(P-theta(ALPHA**2*k))*S)/P for k in range(1, P)}
    points[0], points[P] = S, T
    q, p = abs(e(T)), abs(e(S))
    require(q < 1 and p < 1, "periods")
    lengths = {}
    tolerance = arb("1e-52")
    for k, z in points.items():
        rho = abs(e(z)).upper()
        require(0 < rho < 1, "open strip")
        # Floating point only proposes a length. Acb verifies its sufficiency.
        N = ceil(-140/log(float(rho)))
        tail = rho**(N+1)/((N+1)*(1-rho)*(1-q)*(1-p))
        require(tail < tolerance, ("tail", k, N, tail))
        lengths[k] = N
    N = max(lengths.values())
    den = [1/(n*(1-a)*(1-b)) for n, (a, b) in
           enumerate(zip(powers(T, N), powers(S, N)), 1)]
    pad = acb(arb(0, tolerance), arb(0, tolerance))
    F = {}
    for k, z in points.items():
        row = [acb(0) for _ in J]
        for n, term in enumerate(powers(z, lengths[k]), 1):
            row[n % Q] += term*den[n-1]
        F[k] = [sum(row[l]*zeta[j*l % Q] for l in J)+pad for j in J]
    # The reflected point T+S-z(k) is z(109-k) modulo 1, including S,T.
    gamma = {k: [(F[k][j]-F[P-k][-j]).exp() for j in J] for k in points}
    require(all(g.is_finite() and abs(g) > 0 for row in gamma.values() for g in row),
            "gamma enclosures")
    return gamma


def first_weights(A, E):
    H = [prod(E[(m-j) % Q]/E[(-m-j) % Q] for m in A) for j in J]
    return [H[-j] if (-j) % Q in A else H[j] for j in J]


def direct_weights(A, gamma):
    def G(k, j):
        row = gamma[k]
        return prod(row[(j+m) % Q]/row[(j-m) % Q] for m in A)

    # At a constant orbit use S+j/19 on the lower face and T+j/19
    # on the upper face, according to the contour at j/19.
    H = [[G(k, j) if k or (-j) % Q not in A else G(P, j) for j in J] for k in K]
    return [sum(prod(H[h][j] for h in orbit(k)) for k in K) for j in J]


def main():
    ctx.prec = 280
    verify_coordinates()
    lam = next(z for z in acb_poly([-1, 12, 7, 1]).roots(
        tol=arb("1e-78"), maxprec=512) if z.imag > 0)
    T = (lam-1)/Q
    S = T/lam
    zeta = [e(arb(j)/Q) for j in J]
    gamma = gamma_table(T, S, zeta)
    E = [g/gamma[P][0] for g in gamma[P]]
    s2 = (lam-1)**2/lam
    factor = (lam-1)**3/(lam**3-1)

    def fourier(values, r):
        return sum(values[j]*zeta[r*j % Q] for j in J)

    checks = 0
    worst = arb(0)
    for A in combinations_with_replacement(range(1, Q), 3):
        if sum(A) % Q:
            continue
        positive = first_weights(A, E)
        negative = first_weights([(-m) % Q for m in A], E)
        phase = 9*sum((m-h)**2 for m in A for h in A if m < h)
        D = (lam-1)**3*zeta[phase % Q]/(lam**6*prod(
            E[(-m-h) % Q] for m in A for h in A))
        weights = direct_weights(A, gamma)
        for r in range(1, Q):
            c1 = fourier(positive, r)
            c2 = D/s2*fourier(negative, r)
            recurrence = c1**3-3*c1*c2+3*D
            direct = factor*fourier(weights, 3*r)
            require(direct.is_finite() and recurrence.is_finite()
                    and direct.overlaps(recurrence), (A, r, direct, recurrence))
            worst = max(worst, abs(direct-recurrence).upper())
            checks += 1
    require(checks == 60*18 and worst < arb("1e-38"), ("coverage or error", checks, worst))
    print("PASS 2071 labels, 60 lists, 18 characters, 1080 cubic traces")
    print("Largest absolute difference bounded by", worst)


if __name__ == "__main__":
    main()
