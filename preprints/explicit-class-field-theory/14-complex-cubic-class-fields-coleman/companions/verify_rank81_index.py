"""Simultaneous Rubin--Stark checks for rank_two.tex, Sections 5-7.

Run python3 -B verify_rank81_index.py with python-flint 0.9.0. Checks
the chosen places, Dirichlet sums, projectors, integral constants,
analytic bounds and the norm comparison. The determinant and elliptic
gamma input bounds are proved and tested in the companion papers.
"""

from collections import Counter
from fractions import Fraction
from math import factorial, gcd, isqrt

from flint import acb, arb, ctx, fmpz, fmpz_poly, nmod_poly


def require(condition, reason):
    if not condition:
        raise ArithmeticError(reason)


def eta(n):
    return {0: 0, 1: 1, 10: -1}[pow(n, 5, 11)]


def smoothing_81():
    p = 57_395_629
    require(all(p % j for j in range(2, isqrt(p) + 1)), "primality")
    require(p == 1 + 4*3**15 and p % 81 == 1 and p % 11 == 5 and eta(p) == 1,
            "splitting in J_27")
    places = [(24_451_511, 8_918_155), (35_992_621, 16_168_732),
              (54_347_126, 23_655_806)]
    require(len({t % p for t, _ in places}) == 3, "distinct primes in K")
    for t, y in places:
        require((t**3+t-1) % p == 0 and (3*t*t+1) % p != 0, "linear K prime")
        require(((2+t)*y*y-11) % p == 0 and (2*(2+t)*y) % p != 0,
                "linear B prime")
    L = p-1
    require((1-p)**3 == -4*3**15*L**2, "integral exterior product scalar")
    print("Three linear places over", p, "and smoothing factor", -L**3, "pass.")


def operator_81(d):
    """Check twice P_d by the Dirichlet sum before grouping opposite terms."""
    modulus = 3*d
    letters = {}
    coefficients = []
    for j in range(d):
        u = pow(2, j, modulus)
        letters[u] = letters[(-u) % modulus] = j
        z = -sum(a*eta(u+modulus*a) for a in range(11))
        q, r = divmod(z, 11)
        require(r == 0, "integrality of P_d")
        coefficients.append(q)
    require(set(letters) == {i for i in range(modulus) if i % 3}, "real group")
    sums = [0]*d
    for j in range(1, 11*modulus):
        if j % 3:
            sums[letters[j % modulus]] -= j*eta(j)
    require(sums == [2*11*modulus*a for a in coefficients], "Dirichlet sum")
    require(sum(coefficients) == 0 and eta(3) == 1, "augmentation")
    return coefficients


def support_81(d):
    # Twice d times the idempotent on C_d. X represents c sigma.
    mod = 2*d
    projected = [0]*mod
    for j in range(d):
        z = (d if j == 0 else 0)-1
        projected[(d+1)*j % mod] += z
        projected[((d+1)*j+d) % mod] -= z
    squared = [sum(a*projected[(i-j) % mod] for j, a in enumerate(projected))
               for i in range(mod)]
    require(squared == [mod*a for a in projected], "idempotent")
    require(sum(projected[::2]) == sum(projected[1::2]) == 0, "no invariants")
    require(all(projected[i] == -projected[(i+d) % mod] for i in range(mod)),
            "minus sign")
    require(projected[0] == d-1, "dimension of the selected summands")


def check_forward_81():
    smoothing_81()
    top = operator_81(27)
    for d in (3, 9, 27):
        require(operator_81(d) == [sum(top[j::d]) for j in range(d)], "projection")
        support_81(d)
        orders = Counter(d//gcd(d, b) for b in range(1, d))
        require(orders == {e: 2*e//3 for e in (3, 9, 27) if e <= d},
                "nonconstant orders")
        require(all(4*d % (p-1) for p in (11, 31)), "cyclotomic degree")
        print("d =", d, "nonconstant orders:", dict(sorted(orders.items())))
    require(operator_81(3) == [-1, 0, 1], "first layer sign")


def det_dirichlet(d, logs):
    R = 3*d
    c = [0]*d
    for j in range(1, 11*R):
        if j%3 and j%11:
            c[logs[j%R]] -= j*int(fmpz(j).jacobi(11))
    require(all(x%(11*R) == 0 for x in c), "imprimitive Dirichlet sum denominator")
    p = fmpz_poly([x//(11*R) for x in c])
    return p.resultant(fmpz_poly.cyclotomic(d))


def coefficients(N):
    # Standard representation of S_3 times the quadratic character.
    a = [1]*(N+1)
    composite = bytearray(N+1)
    for p in range(2, N+1):
        if composite[p]:
            continue
        for j in range(2*p, N+1, p):
            composite[j] = 1
        if p in (3, 11):
            for j in range(p, N+1, p):
                a[j] = 0
            continue
        if p == 31:
            tr, det = 1, 0
        else:
            X = nmod_poly([0, 1], p)
            f = nmod_poly([-1, 1, 0, 1], p)
            tr = f.gcd(pow(X, p, f)-X).degree()-1
            det = int(fmpz(p).jacobi(31))
        tr *= int(fmpz(p).jacobi(11))
        u, v, m = 0, 1, p
        while m <= N:
            u, v = v, tr*v-det*u
            for j in range(1, N//m+1):
                if j%p:
                    a[j*m] *= v
            m *= p
    return a


def theta_check(a):
    """Independent coefficient check from the three ideal classes of Q(sqrt(-31))."""
    N = len(a)-1
    counts = [0]*(N+1)
    # The two inverse nonprincipal classes have the same theta series.
    for A, C, sign in ((1, 8, 1), (2, 4, -1)):
        # 4*A*Q = (2*A*x+y)^2 + 31*y^2 and similarly with x, y exchanged.
        xmax = isqrt(4*C*N//31)
        ymax = isqrt(4*A*N//31)
        for x in range(-xmax, xmax+1):
            for y in range(-ymax, ymax+1):
                n = A*x*x+x*y+C*y*y
                if 1 <= n <= N:
                    counts[n] += sign
    for n in range(1, N+1):
        twisted = counts[n]*eta(n) if n % 3 else 0
        require(twisted == 2*a[n], f"quadratic form cross-check at {n}")


def bounds(d, norm0, analytic_bound, index_bound):
    R, g = 3*d, d//3
    logs = {s*pow(2, j, R)%R:j for j in range(d) for s in (-1, 1)}
    require(det_dirichlet(d, logs) == norm0, "Dirichlet product")
    A = 11*R*arb(31).sqrt()/(2*arb.pi())
    N = 20*88*g
    a = coefficients(N)
    theta_check(a)
    p, q = [arb(0)]*d, [arb(0)]*d
    for n in range(1, N+1):
        if a[n]:
            i = logs[n%R]
            p[i] += a[n]*A/n*(-n/A).exp()
            q[i] += a[n]*(n/A).expint(1)
    tail = 2*A*(-(N+1)/A).exp()/(1-(-1/A).exp())
    root = (2*arb.pi()*acb(0, 1)/d).exp()
    product = arb(1)
    for b in range(1, d//2+1):
        if b%3 == 0:
            continue
        v = abs(sum(x*root**((j*b)%d) for j, x in enumerate(p)))
        w = abs(sum(x*root**((j*b)%d) for j, x in enumerate(q)))
        product *= (v+w+tail)**2
    length = 4*d/arb(3).sqrt()*(arb(3)**(arb(2*d+3)/(4*d))*arb(11)**arb("0.75")/2).acosh()
    cov = arb.pi()**g/factorial(g)*(length**2/2)**g/(g+1)
    bound = product*norm0/2**(2*g)*(arb(d)/arb(3).sqrt())**g/cov
    require(product < analytic_bound and bound < index_bound, 'Mellin sum or relative index')
    print(f"d = {d}, product bound {product.str(10)}, index bound {bound.str(10)}.")


def gap(d, known_index):
    """Apply the printed bounds with exact rationals to inequality (10)."""
    h = 2*d//3
    lo, prev, ratio, candidate_index, upper = {
        3: (Fraction("138.36"), Fraction("1.12"), 123, 2, Fraction("0.023")),
        9: (12556*10**9, Fraction("138.37"), 9*10**10, 2, Fraction("3e-8")),
        27: (73319*10**54, 12557*10**9, 583*10**43, 176*10**25, Fraction("0.00029")),
    }[d]
    require(lo > ratio * prev, "determinant ratio")
    error = Fraction(15, 10**156)
    scaled = 2 * 10**153 * error
    gap_bound = (Fraction(known_index*candidate_index, ratio) * scaled**h
                 * Fraction(27, h)**(h//2))
    require(gap_bound < upper < 1, "contradiction for a nonzero norm")
    print(f"d = {d}, upper bound on the norm expression < {float(upper)}.")


if __name__ == "__main__":
    ctx.prec = 192
    check_forward_81()
    for row in ((3, 12, 5719, 116), (9, 38208, 460*10**12, 15*10**9),
                (27, 457884146315034624, 1214*10**49, 64*10**39)):
        bounds(*row)
        gap(row[0], row[3])
    print("PASS. The regulator equality remains open.")
