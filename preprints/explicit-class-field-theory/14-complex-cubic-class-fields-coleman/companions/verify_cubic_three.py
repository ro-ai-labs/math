"""Finite checks for the last cubic inertia layer in cubic_three_completion.tex.

Run with python3 -BO verify_cubic_three.py beside verify_robert_seeds.py.
The arrays at n=2 exhaust the indicated algebraic hypotheses, independently
of which arrays occur as divisors. At n=3 we use a deterministic sample.
"""

from itertools import product
from math import comb, isqrt, prod
from random import Random

from verify_robert_seeds import arb, ctx, ray_log, require


def seeds():
    ctx.prec = 256
    h0, h1 = (ray_log(3, j, 1) - ray_log(3, j, -1) for j in (0, 1))
    unit = (-12 * (h0 + 2*h1)).exp()
    trace = unit + 1/unit
    require(abs(trace - 839) < arb(2)**-170, "real trace")
    print("Inert trace", trace)

    # Test every ambiguity U_1 = eta * w_0^(+/-2) in the seed lemma.
    # At 67 the norm symbol detects the cubic root of unity. At 379
    # every root of unity in mu_6 is a cube but U_1 has distinct symbols.
    for p in (67, 379):
        roots = [r for r in range(p) if (r**3+r-1) % p == 0]
        require(len(roots) == 3, "split prime")
        for z in (z for z in range(p) if (z*z+z+1) % p == 0):
            w = [(r*r-r*z*z) % p for r in roots]
            require(prod(w) % p == -z*z % p, "norm of w_0")
            for sign, k, e in product((-1, 1), range(3), (-2, 2)):
                values = [sign * z**k * pow(x, e, p) % p for x in w]
                norm = prod(values) % p
                require(pow(norm, 6, p) == 1 and norm**2 % p != 1, "primitive norm")
                symbols = [pow(x, (p-1)//3, p) for x in values]
                if p == 67:
                    require(prod(symbols) % p != 1, "nontrivial norm symbol")
                else:
                    require(len(set(symbols)) == 3, "nonconstant symbols")
    print("U_1 symbols at 67 and 379 passed")


def inert_choices():
    """Compare arithmetic Frobenius by ideal classes and by cubic residues."""
    counts = [0, 0, 0]
    for p in range(7, 3000, 6):
        if p == 31 or any(p % d == 0 for d in range(2, isqrt(p)+1)):
            continue
        if any((x**3+x-1) % p == 0 for x in range(p)):
            continue
        # The two values of omega=(1+sqrt(-31))/2 specify q and its conjugate.
        roots = [a for a in range(p) if (a*a-a+8) % p == 0]
        zetas = [z for z in range(p) if (z*z+z+1) % p == 0]
        require(len(roots) == len(zetas) == 2, "split in the two quadratic fields")
        # A generator of q*A or q*bar(A) must have norm 5p.
        # Enumerate x+y*omega up to sign via (2x+y)^2+31*y^2 = 20p.
        generators = []
        for y in range(1, isqrt(20*p//31)+1):
            t = isqrt(20*p-31*y*y)
            if t*t+31*y*y == 20*p:
                for v in (t, -t):
                    generators.append(((v-y)//2, y))
        orientations = []
        for a in roots:
            signs = [j for j, r in ((-1, 2), (1, 4))
                     if any((x+a*y) % p == 0 and (x+r*y) % 5 == 0
                            for x, y in generators)]
            require(len(signs) == 1, "unique class")
            j = signs[0]
            orientations.append(j)
            for z in zetas:
                eps = (29-3*(2*a-1)*(1+2*z))*pow(2, -1, p) % p
                symbol = pow(z*z*eps, (p-1)//3, p)
                require(symbol == pow(z, 2*((p-1)//3)+j, p), "inert orientation")
                require((symbol == 1) == ((p-1)//3 % 3 == j % 3), "prime choice")
        require(sum(orientations) == 0, "opposite classes")
        counts[(p-1)//3 % 3] += 1
    require(counts == [21, 25, 25], "inert coverage")
    print("Inert primes below 3000 by residue 1, 4, 7 modulo 9", counts)


def jacobi(n, p):
    """Compute J(chi^a,chi^a) at every embedding, including precision p^2."""
    m, h = 3**n, 3**(n-1)
    require(all(p % d for d in range(2, isqrt(p)+1)), "prime")
    require((p-1) % m == 0 and (p-1) % (3*m) != 0, "exact level")
    # x -> x^p lifts the nonzero residues to roots of unity modulo p^2.
    terms = [pow(x*(1-x), p*((p-1)//m), p*p) for x in range(2, p)]
    sums = {a: sum(pow(t, a, p*p) for t in terms) % (p*p)
            for a in range(1, m) if a % 3}
    for a, value in sums.items():
        require(value*sums[m-a] % (p*p) == p, "Jacobi norm")
        require((value % p == 0) == (2*a < m), "Jacobi divisor")
    # v_{gamma^i P}(J) = v_P(gamma^(-i) J), in powers of u = gamma - 1.
    v = [1 if sums[pow(4, -i, m)] % p == 0 else -1 for i in range(h)]
    require(sum(v) == 1, "signed half sum")
    return tuple(sum(x*comb(i, j) for i, x in enumerate(v)) % 3 for j in range(h))


# In F_3[t,u]/(t^3,u^h) row i lists the coefficients of t^i u^j.
def mul(a, b):
    h = len(a)//3
    c = [0]*len(a)
    for k, x in enumerate(a):
        if x:
            for start in range(0, len(a)-k, h):
                for j in range(start, start+h-k%h):
                    c[k+j] += x*b[j]
    return tuple(x % 3 for x in c)


def inverse(a):
    # Frobenius gives a^h = a(0,0), with a(0,0)^2 = 1 for units.
    h = len(a)//3
    one = (1,) + (0,)*(len(a)-1)
    b = (a[0],) + one[1:]
    for _ in range(h-1):
        b = mul(b, a)
    require(mul(b, a) == one, "unit inverse")
    return b


def rings(n, jac):
    h = 3**(n-1)
    zero = (0,)*h
    t = zero + (1,) + (0,)*(2*h-1)

    def target(b, lam):
        # B = t*b + z, T = t - z/b where z = lam*u^(h-1).
        z = (0,)*(h-1) + (lam,) + zero*2
        B = z[:h] + b[:2*h]
        inv = inverse(b)
        T = tuple((x-y) % 3 for x, y in zip(t, mul(z, inv)))
        out = mul(T, B)
        require(T[0] == 0 and out == zero*2 + b[:h], "target reduction")
        W = mul(jac + zero*2, inv)[:h] + zero*2
        require(mul(W, out) == zero*2 + jac, "Jacobi match")
        return T

    def residual(T, E):
        # T*E must belong to t*(t,u) when E has augmentation zero.
        rhs = tuple(-x % 3 for x in mul(T, E))
        require(rhs[:h+1] == (0,)*(h+1), "auxiliary divisibility")
        return rhs

    def correct(inv, D, rhs):
        P = mul(inv, rhs[h:] + zero)
        require(P[0] == 0 and mul(P, D) == rhs, "augmentation-zero correction")

    if n == 2:
        # Distinct b modulo t^2 give distinct t*b. Deduplicate right sides
        # only after checking every T and every augmentation-zero E.
        units = [(a,) + v + zero for a in (1, 2) for v in product(range(3), repeat=2*h-1)]
        operators = {target(b, lam) for b in units for lam in range(3)}
        cases = {residual(T, (0,) + v) for T in operators
                 for v in product(range(3), repeat=3*h-1)}
        require((len(operators), len(cases)) == (7, 243), "coverage")
        for b in units:
            inv, D = inverse(b), zero + b[:2*h]
            for rhs in cases:
                correct(inv, D, rhs)
        print("n=2 targets", 3*len(units), "auxiliary arrays", 3**(3*h-1),
              "operators", len(operators), "distinct corrections", len(units)*len(cases))
    else:
        rng = Random(31)

        def sample(first):
            return (first,) + tuple(rng.randrange(3) for _ in range(3*h-1))

        for _ in range(1000):
            T = target(sample(rng.choice((1, 2))), rng.randrange(3))
            b = sample(rng.choice((1, 2)))
            correct(inverse(b), zero + b[:2*h], residual(T, sample(0)))
        print("n=3 sampled corrections 1000")


def main():
    seeds()
    inert_choices()
    for n, primes in ((2, (37, 577, 1117)), (3, (271, 379, 919)), (4, (811, 1297, 3079))):
        vectors = {jacobi(n, p) for p in primes}
        require(len(vectors) == 1, "consistent Gamma orbit")
        print("Jacobi level", n, "primes", primes, "sums", len(primes)*2*3**(n-1))
        if n <= 3:
            rings(n, vectors.pop())
    print("PASS cubic inertia checks")


if __name__ == "__main__":
    main()
