"""Exact identities and finite branch checks for primitive specialization.

The geometry of the covers, specialization and height estimates are proved
in the manuscript. Run with python3 -BO and python-flint.
"""

from collections import Counter
from math import gcd, isqrt

from flint import fmpz_mpoly_ctx, fmpz_poly


def require(condition, detail):
    if not condition:
        raise ArithmeticError(detail)


def four_genus(g, h, fixed):
    # Riemann--Hurwitz for the involution on an etale degree h cover.
    return 4 + 2*h*(g-1) - fixed


def trace(f, p):
    """Frobenius trace for a smooth monic model of odd residue characteristic."""
    roots = Counter(i*i % p for i in range(p))
    require(f.leading_coefficient() == 1 and f.resultant(f.derivative()) % p,
            "smooth monic model")
    infinity = 1 if f.degree() % 2 else 2
    return p+1-infinity-sum(roots[int(f(i)) % p] for i in range(p))


def linear_example():
    w = fmpz_poly([0, 1])
    u = w**2-1
    f = u*(u-1)*(u-4)
    require(f.degree() == 6 and f.gcd(f.derivative()) == 1, "smooth sextic")
    fibres = [(f.gcd(u-a)).degree() for a in (0, 1, 4)]
    require(fibres == [2, 2, 2], "branch fibres on E")
    # Under the isogeny, 0 maps to infinity and 1,4 map to T'.
    require(four_genus(2, 2, 2*sum(fibres[1:])) == 0, "double quotient")
    # f times the abscissa of phi(P)+T' is 9u^2.
    require(9*u**2+f == u*(u+2)**2 and 9*u**2+9*f == 9*u*(u-2)**2,
            "remaining square classes on the twist")

    x = w
    v = x*(x+1)*(x+9)
    require((trace(f, 7), trace(v, 7)) == (-4, 0), "double example traces")
    denom = (u-1)*(u-4)
    require(9*u+denom == (u+2)**2 and 9*u+9*denom == 9*(u-2)**2,
            "square classes after translation by T'")
    slope = v.derivative()
    require(v(3) == 12**2 and slope(3) == 2*12*4, "tangent at C0")
    require(4**2-10-2*3 == 0 and 4*3-12 == 0, "twice C0")
    # Compare phi(psi(X,Y)) with the tangent formula at a variable point.
    # phi(u,y)=(y^2/u^2,y(1-4/u^2)). Clear denominators and set Y^2=v.
    d = slope**2 - 4*v*(10+2*x)
    require(d == (x**2-9)**2, "dual composition, first coordinate")
    require(x**2*(slope*(4*v*x-d)-8*v**2) == (x**2-9)*(v**2-64*x**4),
            "dual composition, second coordinate")

    t_num, s_num, den = w**2+1, w**2-1, 2*w
    require(t_num.gcd(den) == 1 and t_num**2-den**2 == s_num**2,
            "degree-two parametrization")
    # Put z=y/s. Work in Z[z,s] modulo the monic relation in z.
    z, s = fmpz_mpoly_ctx.get(("z", "s")).gens()
    u = s**2
    rel = z**2 - (u-1)*(u-4)
    x, xc = 2*u-5+2*z, 2*u-5-2*z
    y, yc = 2*s*x, 2*s*xc
    require((y**2-x*(x+1)*(x+9)) % rel == 0, "lift to E'")
    require(y**2 == 4*u*x**2, "psi abscissa")
    require((y*(x**2-9)-8*x**2*s*z) % rel == 0, "psi ordinate")
    require((x*xc-9) % rel == 0 and (x**2*yc-9*y) % rel == 0,
            "conjugate of Q equals -Q+T'")
    print("Double cover, tangent, dual composition and conjugate lift verified")


def square_root_example():
    t = fmpz_poly([0, 1])
    f = t*(t**2-3)*(t**2-4)
    require((trace(f, 5), trace(t**3-4*t, 5)) == (-2, 2), "quartic example traces")
    u = t**3-3*t
    require(f.degree() == 5 and f.gcd(f.derivative()) == 1, "smooth quintic")
    require(u-2 == (t-2)*(t+1)**2 and u+2 == (t+2)*(t-1)**2,
            "cubic critical fibres")
    require(u**3-4*u == (t**2-1)**2*f, "degree-three map to E")
    # Infinity is a branch point of the odd-degree model.
    fibres = [f.gcd(u-a).degree() for a in (0, 2, -2)] + [1]
    require(fibres == [3, 1, 1, 1], "branch fibres over E[2]")
    require([four_genus(2, 4, 4*b) for b in fibres] == [0, 8, 8, 8],
            "quartic quotient genera")
    # For translation by (0,0), x(P+T)=-4/u. The three square tests
    # are f times x(P+T), x(P+T)-2 and x(P+T)+2.
    for sign in (-1, 1):
        require((t**2-4)*(-4+2*sign*u)
                == 2*(2+sign*t)*((t-2*sign)*(t+sign))**2, "square class")
    w = t
    numerator, denominator = 8*w*(1-w**2), (1+w**2)**2
    require(numerator.gcd(denominator) == 1, "degree-four parametrization")
    for sign in (-1, 1):
        require(2*(2*denominator+sign*numerator)
                == (2*(1-w**2+2*sign*w))**2, "parametrized square")
    print("Cubic map, branch fibres 3,1,1,1 and quotient genera 0,2,2,2 verified")


def genus_two_orders():
    """Check both elliptic covers and the isogenies that produce them."""
    x = fmpz_poly([0, 1])

    # The normalized degree-three map takes y^2=x^3+a to Y^2=X^3-27a.
    # X=(x^3+4a)/x^2. The second map rescales X,Y by 1/9,1/27.
    for a in (6, -162):
        num = x**3+4*a
        require((x**3+a)*(x**3-8*a)**2 == num**3-27*a*x**6,
                "three-isogeny")
        require(x*num.derivative()-2*num == x**3-8*a, "differential")
    require(-27*(-162) == 6*9**3, "dual rescaling")
    require((trace(x**6+6, 7), trace(x**3-162, 7)) == (0, 4), "order three")
    w = x**3-648
    require(w**3+6*9**3*x**6 == (x**3-162)*(x**3+1296)**2, "cubic lift")
    require([p+1-trace(w, p) for p in (5, 7)] == [6, 13], "torsion on W")
    require(w(9) == 9**2 and 9**3+17496 == 135**2, "descent witnesses")
    require(1+6*3**6 == 7*25**2 and 7*9**2 == 9**3-162, "twist seven")
    require(9**3-648 == 9**2 and 9*(9**3+1296) == 25*9**3, "dual at (9,9)")
    require([1+sum((x0**3-162-7*y0**2) % p == 0
                   for x0 in range(p) for y0 in range(p)) for p in (5, 31)] == [6, 43],
            "torsion on twist seven")
    require(-648 == -2*18**2 and -27*(-648) == 17496 == 6*54**2, "fields")
    require((1+2*x+(1-x)**2) % (x**2+2) == 0, "split prime valuations")
    require(135 == 5*27 and 54 == 2*27 and 5**2-6*2**2 == 1, "unit")
    for d in (-648, 17496):
        # Recover x and y from a+b sqrt(d) using 3a^2 b + d b^3 = 1.
        # With X=3/b, Y=9a/b these two values have image a^2-d b^2
        # and a(a^2+3d b^2). Clear the denominators 3b and 27b^3.
        num = 1-d*x**3
        require(num-3*d*x**3 == 1-4*d*x**3 and
                num+9*d*x**3 == 1+8*d*x**3, "inverse descent map")
        require((1-4*d*x**3)**3+27*d*x**3 == num*(1+8*d*x**3)**2,
                "three-isogeny on W")
    # The second stationary value of u^3-9t^2u^2-648 is negative.
    require(w(6*x**2)-9*x**2*(6*x**2)**2 == -108*x**6-648, "unique real lift")

    # The degree-four isogeny is the composition of two two-isogenies.
    for a, b in ((5, 4), (17, 72)):
        c, d = -2*a, a*a-4*b
        num = x**2+a*x+b
        require(num*(x**2-b)**2 == num*(num**2+c*num*x+d*x**2), "two-isogeny")
        require(num**2+c*num*x+d*x**2 == (x**2-b)**2, "dual composition")
    require((x+9)*(x+8)*x == x*(x**2+17*x+72), "translate second kernel")
    require(x**2-34*x+1+36*x == (x+1)**2, "dual abscissa")
    require((x-1)*(x-9)+16*x == (x+3)**2 and
            (x-1)*(x-9)+4*x == (x-3)**2, "torsion translate")
    f = (x**2-2)*(x**2-1)*(x**2+2)
    require((trace(f, 7), trace(x*(x+1)*(x+4), 7),
             trace(x*(x**2-34*x+1), 7)) == (-4, 0, 0), "order four")
    quartic = 2*((x+1)**2-12*x)**2-((x+1)**2+12*x)**2
    require(quartic == x**4-68*x**3+6*x**2-68*x+1, "quartic lift")
    require(quartic.resultant(quartic.derivative()) == -2**29*3**6, "smoothness")
    require(quartic(0) == 1 and quartic(-1) == 12**2, "quartic points")
    require([p+1-trace(quartic, p) for p in (5, 7)] == [10, 8], "torsion bound")
    print("Order three and four: isogenies, elliptic covers, traces and points verified")


def branch_checks():
    for g in range(2, 65):
        zero = {(2**k, b) for k in range(1, 9) for b in range(2*g+3)
                if four_genus(g, 2**k, b*2**k) == 0}
        require(zero == {(2, 2*g), (4, 2*g-1)}, ("even", g))
        for prime in (3, 5):
            for k in range(1, 9):
                require(four_genus(g, prime**k, 2*g+2) > 0, ("odd", g, prime, k))

        # A stable component has stabilizer exponent N and order q >= N.
        # The maximum possible fixed-point count gives a lower genus bound.
        small = set()
        for n in range(2, 257):
            for q in (n, 2*n, n*n, n**3):
                fixed = 4*g*q//n if n % 2 == 0 else 2*g+2
                if four_genus(g, q, fixed) <= 4:
                    small.add(n)
        require(small == ({2, 3, 4} if g == 2 else {2}), ("prime powers", g))
        # Index roots by Z/(2g+1), with inversion i -> -i fixing -1
        # (index zero). Each root has two preimages under t -> t^2.
        n = 2*g+1
        full = (1 << n)-1
        for a, b in ((1, 0), (0, 1), (1, 1)):
            counts = Counter()
            for i in range(n):
                mask = (a << i) ^ (b << (-i % n))
                counts[min(mask, full ^ mask)] += 2
            largest = max(counts.values())
            require(largest == (4 if a == b else 2), ("reciprocal", g, a, b))
            require(four_genus(2*g, 2, 2*largest) >= 8, ("reciprocal genus", g))
    print("Branch checks for genera 2 through 64 and orders through 256")


def genus_five():
    a, b, u, x, m = fmpz_mpoly_ctx.get(("a", "b", "u", "x", "m")).gens()

    def cubic(t):
        return a*(t**3+1)+b*(t**2+t)

    require(cubic(x**4) == (x**4+1)*(a*x**8+(b-a)*x**4+a),
            "octic cofactor")
    # Clear u^3 after substituting w=u+1/u and v=z/u².
    require(cubic(u**2) == (u**2+1)*(a*(u**2+1)**2+(b-3*a)*u**2),
            "elliptic quotient")
    require((u**2+1)**2-4*u**2 == (u**2-1)**2, "genus-two quotient")
    # Inversion x -> m²/x on y²=32a x(x²−1)(x²−m⁴).
    poly = x*(x**2-1)*(x**2-m**4)
    require(m**2*x*(m**4-x**2)*(m**4-m**4*x**2) == m**6*poly,
            "involution on the genus-two quotient")
    print("Genus-five factorization, quotient equations and inversion verified")


def image_counts():
    # Ignore poles and parameters with f(t)=0. The limits follow from the
    # positive definite forms in the two pairs of homogeneous coordinates.
    for k, height, expected in [(2, 10**5, 63676), (4, 10**8, 2730)]:
        limit = isqrt(2*height) if k == 2 else isqrt(isqrt(4*height))
        counts = Counter()
        for a in range(-limit, limit+1):
            for b in range(1, limit+1):
                if not a or gcd(a, b) != 1:
                    continue
                if k == 2:
                    x, y = a*a+b*b, 2*a*b
                else:
                    x, y = 8*a*b*(b*b-a*a), (a*a+b*b)**2
                delta = gcd(x, y)
                require(delta == (k if a*b % 2 else 1), "parity and gcd")
                if max(abs(x), abs(y)) > height*delta:
                    continue
                if (k == 2 and x == abs(y)) or (k == 4 and x in (0, 2*y, -2*y)):
                    continue
                counts[(x//delta*(1 if y > 0 else -1), abs(y)//delta)] += 1
        require(Counter(counts.values()) == {k: expected}, "image multiplicities")
        print(f"Degree {k}, height {height}, {len(counts)} distinct parameters")


if __name__ == "__main__":
    linear_example()
    square_root_example()
    genus_two_orders()
    branch_checks()
    genus_five()
    image_counts()
