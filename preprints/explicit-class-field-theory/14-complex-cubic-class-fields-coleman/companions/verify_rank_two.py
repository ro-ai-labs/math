"""Independent finite checks for rank_two.tex. Run python3 -B verify_rank_two.py.

Requires python-flint 0.9.0. The only analytic input is the interval data for
the 13-smoothed logarithms in Paper 14. This does not certify their tails or
prove the metric equality or the Rubin--Stark conjecture.
"""

from itertools import permutations, product
import json
from math import lcm, prod
from pathlib import Path

from flint import acb, arb, ctx, fmpz, fmpz_mpoly_ctx, fmpz_poly

DATA = Path(__file__).resolve().parents[1] / "results" / "bcg_R81_logs.json"


def require(condition, reason):
    if not condition:
        raise ArithmeticError(reason)


def pell_pair(t, w):
    trace = (20 - 13*t - 22*t*t + (-1 + 3*t*t)*w + (-7 + 5*t + 7*t*t)*w*w)
    coeff = (4 - 19*t + 17*t*t + (2*t - 3*t*t)*w + (-2 + 7*t - 6*t*t)*w*w)
    return trace, coeff


def unit_identities():
    d, w, t = fmpz_mpoly_ctx.get(("d", "w", "t"), ordering="lex").gens()

    def reduce_polynomial(p):
        return ((p % (d*d + 2 + t)) % (w**3 - 3*w + 1)) % (t**3 + t - 1)

    base = t+t*t
    require(not reduce_polynomial(base**2 - d**2 - 4), "base-unit discriminant")
    z = w
    numerator = 1
    for _ in range(3):
        trace, coeff = pell_pair(t, z)
        require(not reduce_polynomial(trace**2 - (d*coeff)**2 - 4), "Pell identity")
        numerator = reduce_polynomial(numerator * (trace + d*coeff))
        z = reduce_polynomial(z*z - 2)
    require(z == w, "cyclotomic order")
    # The numerator is 8 times the relative norm of V_1.
    require(not reduce_polynomial(numerator**2 - 4*(base + d)**4), "norm of A")
    require((w*w - 2 - w) == (w - 2)*(w + 1), "uniformizer difference")


def angle():
    # Real root of t^3+t=1 enclosed by dyadic bisection.
    scale = 2**800
    lo, hi = 0, scale
    while hi - lo > 1:
        mid = (lo + hi)//2
        if mid**3 + mid*scale**2 < scale**3:
            lo = mid
        else:
            hi = mid
    r = arb(lo, 1)/scale
    t = acb(-r/2, (1 + 3*r*r/4).sqrt())
    d = (-2 - t).sqrt()
    if abs(t + t*t + d) < 2:
        d = -d
    u = (t + t*t + d)/2
    require(abs(u) > 1, "orientation")

    omega = acb(-1, arb(3).sqrt()) / 2
    logs = []
    for j in range(3):
        w = 2*(2*arb.pi()*pow(2, j, 9)/9).cos()
        trace, coeff = pell_pair(t, w)
        logs.append(4*abs((trace + d*coeff)/2).log())
    require((sum(logs) - 8*abs(u).log()).contains(0), "constant component")
    fourier = sum(omega**j * x for j, x in enumerate(logs))
    require(22 < abs(fourier) < 23, "nonconstant coefficient")
    require(pow(2, 8, 81) == 13 and (-8) % 3 == 1, "smoothing shift")

    data = json.loads(DATA.read_text(encoding="utf-8"))
    require(data["parameters"] == [81, 180, 140, 78], "gamma parameters")
    b = [arb(v[0]) for v in data["logs13"]]
    require(len(b) == 27 and all(x.is_finite() for x in b), "interval data")
    # Multiply each input by its weight before summation to limit interval growth.
    weight = -4/((13+omega)*fourier)
    z = sum(weight * omega**(j % 3) * value for j, value in enumerate(b))
    require(2 * 10**156 * abs(z-1) < 5, "angle")
    require(25 * 10**311 < 4 * 10**312, "trace gap")
    print("Projected z-1:", (z-1).str(10))


def arithmetic():
    # Local data at 11 in K, and action on the conductor-nine real subfield.
    x = fmpz_poly([0, 1])
    cubic = x**3 + x - 1
    require(cubic.resultant(cubic.derivative()) == 31, "cubic discriminant")
    require(all(int(cubic(i)) % 2 for i in range(2)), "cubic irreducibility")
    require([i for i in range(11) if cubic(i) % 11 == 0] == [9], "type (1,2)")
    require(all(q % 9 not in (1, 8) and pow(q, 3, 9) in (1, 8)
                for q in (11, 121)), "inert primes over 11")

    # lambda = eta_{-11} times the cubic character psi(2) = omega.
    sums = [0, 0, 0]
    for j in range(1, 100):
        if j % 3 == 0 or j % 11 == 0:
            continue
        i = next(i for i in range(3) if j % 9 in (2**i, 9 - 2**i))
        sums[i] += j * (1 if pow(j, 5, 11) == 1 else -1)
    require(sums == [198, 0, -198], "Dirichlet value at zero")
    for h in (1, 2):
        multiplier = 1 + x if h == 1 else 1
        require((1 - x**h)*multiplier == 1 - x**2, "quadratic descent sign")

    # The places in T are over simple roots, and one is inert in B/K.
    norms = []
    for p, root, lifts in ((17, 6, []), (433, 142, [20, 413])):
        require(fmpz(p).is_prime() and cubic(root) % p == 0
                and cubic.derivative()(root) % p != 0, "linear prime")
        roots = [s for s in range(p) if (s*s*(2+root)-11) % p == 0]
        require(roots == lifts, "quadratic residues")
        norms.extend([p] * len(roots) if roots else [p*p])
    require(norms == [289, 433, 433], "place norms")
    require(all(q % 9 == 1 and pow(q, 5, 11) == 1 for q in norms), "split in U/B")
    m = lcm(*(q-1 for q in norms))
    require(m == 864 and prod(1-q for q in norms) == -4*18*m*m, "smoothing factor")

    # In Z[C_6], X = c sigma, so c = X^3, sigma = X^4. Project to order six.
    modulus = x**6 - 1
    projector = (3*(1-x**3)*(2-x**4-x**8)) % modulus  # 18 e_6
    require((projector**2 - 18*projector) % modulus == 0, "idempotent")
    for factor in (x-1, x+1, x*x+x+1, x*x-x+1):
        target = 18 if factor == x*x-x+1 else 0
        require((projector-target) % factor == 0, "character component")
    print("Unit identities, Dirichlet sum, split places and integral projector pass.")


def estimates():
    require(3**12 * 11**9 > 27 * 2**12 * (arb(160)/24).sqrt().cosh()**12,
            "unit length")
    require(99 * arb(31).sqrt() < 176 * arb.pi(), "Mellin scale")
    q = (-arb(1)/88).exp()
    require(176 * (1-q).log()**2 / q < 3608, "Hecke derivative")
    require(12 * 3608**2 < 160 * 10**6, "norm bound for gamma")
    require(10**305 * 10**6 == 10**311, "denominator range")


def projective_image():
    def diagonal(v):
        return tuple(v[0] * x for x in v)

    axes = [(1, a, b) for a, b in product((-1, 1), repeat=2)]

    def action(perm, signs):
        return tuple(axes.index(diagonal([signs[i]*v[perm[i]] for i in range(3)]))
                     for v in axes)

    def compose(p, q):
        return tuple(p[i] for i in q)

    def inverse(p):
        return tuple(p.index(i) for i in range(4))

    image = {action(p, s) for p in permutations(range(3))
             for s in product((-1, 1), repeat=3)}
    require(len(image) == 24, "projective group")
    conj = action((1, 0, 2), (1, 1, -1))
    require(sum(i == j for i, j in enumerate(conj)) == 2, "conjugation type")
    conjugates = {compose(compose(p, conj), inverse(p)) for p in image}
    even = {compose(p, q) for p in conjugates for q in conjugates}
    comm = {compose(compose(p, q), inverse(compose(q, p))) for p in even for q in even}
    for group, order in ((even, 12), (comm, 4)):
        require(len(group) == order and
                all(compose(p, q) in group for p in group for q in group), "subgroup")
    require(all(compose(p, p) == tuple(range(4)) for p in comm), "Klein four")
    print("Projective image and two subgroups have orders 24, 12 and 4.")


if __name__ == "__main__":
    ctx.prec = 896
    unit_identities()
    arithmetic()
    angle()
    estimates()
    projective_image()
    print("PASS. The exact metric and Rubin--Stark assertions remain open.")
