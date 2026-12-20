"""Finite checks for hs_kummer.tex. Run with python3 -IBO verify_hs_kummer.py."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import permutations
from math import comb, factorial, isqrt


def check(ok, *message):
    if not ok:
        raise ArithmeticError(message)


def prime(p):
    return p > 1 and all(p % q for q in range(2, isqrt(p) + 1))


def mod(x, q):
    return x.numerator * pow(x.denominator, -1, q) % q


def determinant(matrix, q=0):
    """Gaussian elimination over rationals or Z/q for q prime."""
    a = [list(row) if q else list(map(Q, row)) for row in matrix]
    ans = 1
    for i in range(len(a)):
        if not a[i][i]:
            j = next((j for j in range(i + 1, len(a)) if a[j][i]), None)
            if j is None:
                return 0
            a[i], a[j] = a[j], a[i]
            ans = -ans
        row = a[i]
        ans *= row[i]
        inv = pow(row[i], -1, q) if q else 1 / row[i]
        for v in a[i+1:]:
            b = v[i] * inv
            for j in range(i + 1, len(a)):
                v[j] -= b * row[j]
                if q:
                    v[j] %= q
    return ans % q if q else ans


class E(tuple):
    """Coordinates in the basis 1,x,x²,y,xy,x²y."""
    def __add__(a, b):
        return E(v+w for v, w in zip(a, b))

    def __sub__(a, b):
        return E(v-w for v, w in zip(a, b))

    def __mul__(a, b):
        out = [0]*6
        for i, v in enumerate(a):
            for j, w in enumerate(b):
                if v and w:
                    r = reduce_term(i % 3 + j % 3, i // 3 + j // 3)
                    for k, s in enumerate(r):
                        if s:
                            out[k] += v*w*s
        return E(out)

    def norm(a):
        return determinant([a * v for v in BASIS])

    def __truediv__(a, b):
        return a * b.inverse()

    @lru_cache(None)
    def inverse(a):
        rows = [a*v for v in BASIS]
        d = determinant(rows)
        cof = E(determinant(rows[:i] + [ONE] + rows[i+1:])/d for i in range(6))
        check(a * cof == ONE, "cubic inverse")
        return cof


BASIS = [E(int(i == j) for j in range(6)) for i in range(6)]
ONE, X, _, Y, _, _ = BASIS
ROOTS = X, Y, E(-a-b for a, b in zip(X, Y))


@lru_cache(None)
def reduce_term(i, j):
    if j >= 2:
        return (E([0]*6) - reduce_term(i+1, j-1)
                - reduce_term(i+2, j-2) - reduce_term(i, j-2))
    if i >= 3:
        return reduce_term(i-3, j) - reduce_term(i-2, j)
    return BASIS[i+3*j]


def points(x, y, z):
    b = (y-x)/(z-x)
    return b, b*z/y


def delta(f, g):
    return g[0]/f[0] - f[0]/g[0] - g[1]/f[1] + f[1]/g[1]


def obstruction():
    base = points(*ROOTS)
    for s in permutations(range(3)):
        fixed = [i for i in range(3) if i == s[i]]
        if len(fixed) == 3:
            continue
        first = points(*(ROOTS[i] for i in s))
        second = points(*(ROOTS[s[i]] for i in s))
        n = (delta(first, second) - delta(base, first)).norm()
        if not fixed:
            target = Q((3*89*631)**2, 31**5)
        elif fixed == [0]:
            target = Q((8*9*521)**2, 31**3)
        else:
            target = Q((8*13*17)**2, 31)
        check(n == target, "norm", s, n)
    for p, r in [(3, 2), (89, 75), (631, 385)]:
        check(prime(p) and (r**3+r-1) % p == 0, "root", p)
    print("All five Frobenius norms and the three exceptional roots verified.")


def bernoulli(n):
    b = [Q(1)]
    for j in range(1, n+1):
        b.append(-sum(comb(j+1, i)*b[i] for i in range(j))/(j+1))
    return b


def polynomials(n):
    """Compute P_k by a Stirling transform and F_k independently by h."""
    bern = bernoulli(2*n)
    stirling, rising = [1], [1]
    powers = [[1]]
    out = {}
    for k in range(1, n+1):
        stirling = [0] + [stirling[d-1]+d*stirling[d] for d in range(1, k)] + [1]
        rising = [a+(k-1)*b for a, b in zip([0]+rising, rising+[0])]
        powers.append(rising)
        h = [Q(1)]
        for m in range(1, 2*k+1):
            h.append(-sum(Q(m+(k-1)*j, j+1)*h[m-j] for j in range(1, m+1))/m)
        for d in range(1, k+1):
            a = -factorial(k-1)**2*d*h[k+d]*h[k-d]
            b = -(-1)**d*stirling[d]*sum(
                powers[d][j]*bern[k+j]/(k+j) for j in range(1, d+1))
            check(a == b, "Bernoulli transform", k, d)
        out[k] = [[(-1)**d*stirling[d]*c for c in powers[d]] for d in range(k+1)]
    print("Bernoulli transform checked coefficientwise through k =", n)
    return bern, out


def value(bern, polys, k, t, p=0, smooth=False):
    ans = 0
    for d, row in enumerate(polys[k][1:], 1):
        for j, c in enumerate(row[1:], 1):
            s = k+j
            ans -= t**d*c*bern[s]/s*(1-p**(s-1))*(1-2**s if smooth else 1)
    return ans


def R(t, p, q=0):
    tab = [comb(p, j)*(1-t)**(p-j)*t**j for j in range(p)]
    tab[0] += 1+t**p
    if q:
        tab = [a % q for a in tab]
    n = determinant([[tab[(i-j) % p] for i in range(p)] for j in range(p)], q)
    d = ((2-t)**p+t**p)**p
    return n*pow(d, -1, q) % q if q else Q(n, d)


def H(p, q, x, y, z):
    check(len({x,y,z}) == 3 and all((s**3+s-1)%q == 0 for s in [x, y, z]), "roots")
    b = (y-x)*pow(z-x,-1,q) % q
    a = b*z*pow(y,-1,q) % q
    n = R(b,p,q)*R(pow(a,-1,q),p,q)
    d = R(a,p,q)*R(pow(b,-1,q),p,q)
    check(n % q != 0, "numerator", p)
    return n*pow(d,-1,q) % q


def generation():
    u, v = Q(6823, 10000), Q(6824, 10000)
    check(u**3+u < 1 < v**3+v, "real root interval")
    b0, b1 = [(3*r*r+1)/(3*r*r+4) for r in (u,v)]
    a0, a1 = b0/v**3, b1/u**3
    check(Q(44,100)<b0<b1<Q(45,100) and Q(139,100)<a0<a1<Q(140,100), "bounds")
    check(3*(2+a1) < (2+b0)*(4*a0-1), "dominant ratio")
    q = 293
    check(prime(q), "table prime")
    ps = [p for p in range(3,59) if prime(p)]
    first = [H(p,q,37,42,214) for p in ps]
    second = [H(p,q,42,214,37) for p in ps]
    check(first == [256,211,125,123,109,260,284,186,258,150,264,199,107,191,73], first)
    check(second == [145,48,129,59,4,220,278,117,68,197,119,285,142,61,243], second)
    check(all(r != s for r, s in zip(first, second)), "generation")
    print("Archimedean input bounds and both mod-293 reductions for all 15 small primes verified.")


def measure_values(p, b, t, n):
    """Use finite distributions on (Z/p^b)^2, with no Bernoulli formula."""
    q = p**b
    out = [0]*(n+1)
    half = pow(2,-1,q)
    for m in range(1, q):
        if m % p == 0:
            continue
        # (1-t+tZ)^(p^b) is 1 mod p in Z/(p^b)[Z]/(Z^(p^b)-1).
        # Raising b-1 times more by p gives 1 mod p^b.
        a = (-m) % p**(2*b-1)
        weight = -(-1)**m*half*pow(m,-1,q)
        for u in range(1, a+1):
            if u % p == 0:
                continue
            c = weight*comb(a,u)*pow(t,u,q)*pow(1-t,a-u,q) % q
            for j in range(n+1):
                out[j] = (out[j]+c) % q
                c = c*m*u % q
    return out


def mass(p,b,t):
    arg = 2**(p*(p-1))*R(t,p)
    a = arg-1
    check(mod(a,p**2) == 0, "log domain", p, t)
    s = sum((-1)**(j-1)*a**j/j for j in range(1,b+3))
    return mod(s/p**2,p**b)


def moments():
    bern, polys = polynomials(24)
    for p, n in [(3,0),(3,1),(3,2),(5,0),(5,1),(7,0),(11,0)]:
        k = (p-1)*p**n
        for t in (2,3,7,-1):
            for e in (0,p):
                a = value(bern,polys,k,t,e)
                check(mod(p**(n+1)*a,p) == mod(Q(t**k,2*(p-1)),p), "pole",p,n,t,e)
    print("Leading residue checked with and without the Euler factor at 7 weights.")
    count = 0
    for p,b in [(3,3),(5,2),(7,1)]:
        period = (p-1)*p**(b-1)
        for t in (2,3,4,5,7,-1):
            a = measure_values(p,b,t,24)
            check(a[0] == mass(p,b,t), "logarithm",p,b,t,a[0])
            for k in range(len(a)):
                check(a[k] == a[k % period], "Kummer",p,b,t,k)
                if k >= b:  # removed u have u^k = 0 modulo p^b
                    r = value(bern,polys,k,t,p,True)
                    check(a[k] == mod(r,p**b), "moments",p,b,t,k)
            count += 1
    print(count, "finite distributions verified against independent log, smoothed moments and Kummer congruences.")


def split_checks():
    """Independent coefficient extraction for k=1+(p-1)p^n, up to 2163."""
    check(E((18,3,-1,0,0,0)).norm() == (13*17*31)**2, "D1 norm")
    for p in (3,5,13,17):
        roots = [r for r in range(p) if (r**3+r-1) % p == 0]
        check(len(roots)<3 and (p<13 or roots == [6]), "nonsplit prime",p)
    for p,n,tests in [(7,1,[2,3,4,5,6]),(7,2,[2,6,9,10]),
                      (11,1,[2,3,4,10]),(47,1,[33,45])]:
        k, q = 1+(p-1)*p**n, p**(n+1)
        s = [1]
        for j in range(1,k+1):
            s = [0]+[(s[d-1]+d*s[d])%q for d in range(1,j)]+[1]
        b = bernoulli(2*k) if k <= 111 else []
        for t in tests:
            # Horner in the rising factorial basis, computing P_k(m,t) mod q.
            c = [s[k]*pow(-t,k,q)%q]
            for d in range(k-1,-1,-1):
                c = [(x+d*y)%q for x,y in zip([0]+c,c+[0])]
                c[0] = (c[0]+s[d]*pow(-t,d,q)) % q
            if b:
                a = -sum(c[j]*b[k+j]*p/(k+j) for j in range(1,k+1))
            else:
                # The Bernoulli residue alone suffices at the larger indices.
                a = sum(Q(c[j],k+j) for j in range(1,k+1) if (k+j)%(p-1)==0)
            check(mod(a,p)==mod(Q(1-t*t,24*t),p), "split lemma",p,n,t)
    print("Split-prime congruence checked in 15 cases through k = 2163.")


if __name__ == "__main__":
    obstruction()
    split_checks()
    generation()
    moments()
