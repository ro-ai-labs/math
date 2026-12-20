"""Exact ray-field arithmetic and certified Frobenius orientation.

Requires python-flint. Assumes the three symmetric identities of the text.
"""
from flint import acb, arb, ctx, fmpz_poly as Poly


def check(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


def det3(a, b, c):
    """Norm of a + b*beta + c*beta^2 over the coefficient ring."""
    return (a*((a+c)**2-b*(b+c)) - c*(b*(a+c)-c*(b+c))
            + b*(b*b-c*(a+c)))


def exact():
    x = Poly([0, 1])
    f0 = x**3-x-1
    lam = x*x+x-3
    a, b, c = -x, x*x-5, 2*x*x+3*x-3
    # Pairs represent r + s*u with u^2 = beta^2*u - 1.
    def prod(v, w):
        r, s = v
        R, S = w
        return (r*R-s*S)%f0, (r*S+s*R+x*x*s*S)%f0

    def conj(v):
        r, s = v
        return (r+x*x*s)%f0, -s

    A = (x, 1-x*x)
    B = conj(A)
    check(B == (Poly([]), x*x-1), "sum of inverses")
    u = (Poly([]), Poly([1]))
    cubic = [u, tuple(-v for v in prod(u, B)), tuple(-v for v in A), (Poly([1]), Poly([]))]
    target = [1, -x, x*x-2, 2*x*x+x-3, x*x-2, -x, 1]
    for j in range(7):
        terms = [prod(v, conj(w)) for k,v in enumerate(cubic)
                 for l,w in enumerate(cubic) if k+l == j]
        check(sum(v[0] for v in terms) == target[j] and
              sum(v[1] for v in terms) == 0, "relative sextic")
    disc = a*a*b*b-4*b**3-4*a**3*c-27*c*c+18*a*b*c
    check((disc-(lam**2-1)**2) % f0 == 0, "trace discriminant")
    check((x**4-4-(lam-1)) % f0 == 0, "quadratic discriminant")
    check([f0.resultant(z) for z in (lam-1, lam+1)] == [-19, 7], "conductors")
    f = lambda i: (c+i*(b+i*(a+i))) % f0
    check(f0.resultant(f(2)) == 19 and f0.resultant(f(-3)) == -3241,
          "Eisenstein constant terms")
    check((f(2)*f(-2)-x*x*(lam-1)) % f0 == 0, "paired discriminants")
    for p, r, z in [(7, 5, -3), (19, 6, 2)]:
        check(f0(r) % p == 0 and
              all(v % p == 0 for v in (a(r)+3*z, b(r)-3*z*z, c(r)+z**3)),
              "triple root")
    red = x**3+3*x*x+4*x+1
    check(all(red(i) % 5 for i in range(5)), "irreducible reduction")
    w = ((x-x**5)*(x**5-x**25)*(x**25-x)-3) % red
    check(all(z % 5 == 0 for z in w.coeffs()), "Frobenius orientation")
    check(pow(6, 4, 19) == 4 and pow(5, 4, 7) == 2, "Frobenius label")
    abs_poly = det3(x**6-2*x**4-3*x**3-2*x*x+1,
                    -x**5+x**3-x, x**4+2*x**3+x**2)
    check(abs_poly == Poly([1, 0, -5, -3, 11, 13, -9, -20, 7, 29,
                            7, -20, -9, 13, 11, -3, -5, 0, 1]),
          "absolute polynomial")
    check(abs_poly.discriminant() == -3**12*7**4*19**5*23**6,
          "absolute discriminant")
    print("PASS exact cubic, ramification, discriminants and Frobenius")


def class_action():
    def signed_label(k, j):
        s = 1 if pow(j, 9, 19) == 1 else -1
        power = next(n for n in range(9) if s*4**n % 19 == j % 19)
        v = k*pow(2, -power, 7) % 7
        return s, min(v, 7-v)

    def artin(b7, b19):
        # Remove the positive unit using beta = (5,6), without
        # using the action of beta^4 from the analytic comparison.
        s = 1 if pow(b19, 9, 19) == 1 else -1
        n = next(i for i in range(9) if s*6**i % 19 == b19 % 19)
        v = b7*pow(5, -n, 7) % 7
        return s, min(v, 7-v)

    for b7 in range(1, 7):
        for b19 in range(1, 19):
            s, v = artin(b7, b19)
            for k in range(1, 7):
                for j in range(1, 19):
                    sign, index = signed_label(k, j)
                    t = index*v % 7
                    check(signed_label(b7*k, b19*j) == (s*sign, min(t, 7-t)),
                          "Artin label")
    check(signed_label(-1, 10) == (-1, 3), "identity class")
    check(artin(2-5, 2-6) == (-1, 2), "norm five")
    check(artin(3-5, 3-6) == (1, 3), "norm twenty-three")
    print("PASS 11664 Artin comparisons and the identity class")


def orientation():
    ctx.prec = 200
    r = arb("1.32")
    for _ in range(7):
        r -= (r**3-r-1)/(3*r**2-1)
    r += arb(0, abs(r**3-r-1))
    lo, hi = r.lower(), r.upper()
    check(lo > 1 and lo**3-lo < 1 < hi**3-hi, "real root interval")
    beta = acb(-r/2, -(1/r-r*r/4).sqrt())
    lam = beta**2+beta-3
    T, S = (lam-1)/19, (1-1/lam)/19
    U = (4+T+S)/7
    e = lambda w: (2*acb(w)).exp_pi_i()
    q, p = e(T), e(S)
    z = [e(arb(i)/19) for i in range(19)]
    bound, n = arb(996)/1000, 14000
    check(abs(q)<bound and abs(p)<bound, "nome bounds")
    err = 4*bound**(n+1)/((n+1)*(1-bound)**3)
    check(err < arb("1e-19"), "log remainder")
    cs = [(z[j % 19]-z[-j % 19])/(j*(1-q**j)*(1-p**j)) for j in range(1,n+1)]
    ts, norm_product = [], acb(1)
    for k, d in enumerate((6, 9, 1), 1):
        a, b = e(k*U), e(T+S-k*U)
        check(abs(a)<bound and abs(b)<bound, "argument bounds")
        L = sum(c*(a**j+b**j) for j,c in enumerate(cs,1))
        L += acb(arb(0,err),arb(0,err))
        unit = z[-d]*L.exp()
        lo = (-164, -74, 602)[k-1]
        check(lo < 1000*abs(unit).log() < lo+1, "ordered log interval")
        ts.append(unit+1/unit)
        norm_product *= unit
    check(abs(norm_product) > arb('1.4'), 'branch of u')
    a, b, c = ts
    orient = (a-b)*(b-c)*(c-a)
    check(orient.real > 10 and (lam*lam-1).real > 10, "analytic orientation")
    print("PASS real parts of ordered determinant and lambda^2-1",
          orient.real.str(10), (lam*lam-1).real.str(10))


if __name__ == "__main__":
    exact()
    class_action()
    orientation()
