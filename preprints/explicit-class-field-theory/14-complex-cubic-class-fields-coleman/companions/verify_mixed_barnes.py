"""Finite integral products for the cubic derivative. Run with python-flint."""
from collections import defaultdict
from functools import lru_cache
from itertools import combinations, product
from fractions import Fraction
from math import comb, factorial, gcd, isqrt, lcm, prod
from flint import fmpz_mat, nmod_mat
from flint import acb, arb, ctx

chi = tuple(0 if i == 0 else (1 if pow(i, 5, 11) == 1 else -1) for i in range(11))
steps = (-1,-4,8)


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


def antidifference(f, h):
    # g(x) - g(x+h) = f(x), normalized to mean zero.
    x = [0]*11
    for i in range(10):
        x[(i+1)*h % 11] = x[i*h % 11] - f[i*h % 11]
    q, rem = divmod(sum(x),11)
    require(not rem, "integral antiderivative")
    g = tuple(a-q for a in x)
    require(all(g[j]-g[(j+h)%11] == f[j] for j in range(11)), "difference")
    return g


def face(steps, t):
    for h in steps:
        t = antidifference(t, h)
    return t


def leaves(v):
    def generate(coeff, i, r, depth):
        if i == 3 or depth == 0:
            yield coeff, i, tuple(r)
            return
        g = antidifference(coeff, steps[i])
        yield from generate(g, i+1, r, depth-1)
        s = r.copy()
        s[i] += 1
        yield from generate(g, i, s, depth-1)
    yield from generate(tuple(11**v * x for x in chi), 0, [0]*3, 4+10*v)


def simplex(d, n):
    if d == 0:
        yield ()
    else:
        for i in range(n+1):
            for v in simplex(d-1,n-i):
                yield (i,*v)


def weights(t, n, v=0):
    out = defaultdict(int)
    for coeff, i, r in leaves(v):
        shifts = []
        for j in product(*(range(1+x) for x in r)):
            sign = (-1)**(1 + sum(r)-sum(j))  # negative log
            for z,k in zip(r,j):
                sign *= comb(z,k)
            shifts.append((j,sign))
        for w in simplex(3-i,n):
            x,y,z = m = (0,)*i + w
            a = coeff[(t+sum((m[k]+r[k])*steps[k] for k in range(3)))%11]
            if a:
                for (j0,j1,j2),c in shifts:
                    out[x+j0,y+j1,z+j2] += a*c
    for m in simplex(3,n):
        require(out[m] == -11**v*chi[(t+sum(x*h for x,h in zip(m,steps)))%11], "bulk weight")
    require(sum(out.values()) == -11**v*face(steps,chi)[t],"constant function")
    return out


def root():
    r = arb(2)/3
    for _ in range(6):
        r -= (r**3+r-1)/(3*r**2+1)
    r += arb(0,abs(r**3+r-1))
    require(r.lower()**3+r.lower() < 1 < r.upper()**3+r.upper(), "root bracket")
    return r, acb(-r/2,(1/r-r*r/4).sqrt())


def lambert(t):
    q,p = ((2*(2+t)/11).exp_pi_i(), (2*(4-t*t)/11).exp_pi_i())
    a = arb(2)/3
    require(abs(q)<a and abs(p)<a,"decay")
    s = sum(chi[n%11]*(q**n+p**n)/(n*(1-q**n)*(1-p**n)) for n in range(1,401))
    e = 2*a**401/(401*(1-a)**3)
    return acb(0,-arb(11).sqrt()) * (s + acb(arb(0,e),arb(0,e)))


def local(v, n):
    j = 2+10*v
    modulus = 3**(j + sum((j-1)//3**k for k in range(1, j.bit_length()+1)))
    t = -1
    for _ in range(6):
        t = (t-(t**3+t-1)*pow(3*t*t+1,-1,modulus)) % modulus
    require((t**3+t-1) % modulus == 0 and t%3==2, "3-adic root")
    val = pow(t, 2*11**v, modulus)
    for start in (1,2):
        for (i,j,k),weight in weights(start,n,v).items():
            z = start + i*(1+t)+j*(1-t+t*t)+k*(1-t*t)
            val = val*pow(z,weight,modulus)%modulus
    require(val == 1, "local congruence")
    print("PASS local base",v,n,modulus)


def bins(R):
    m = R//3
    targets={sign*pow(2,j,R)%R:j for sign in [1,-1] for j in range(m)}
    def norm(a,u,v):
        return (a**3-2*a*a*v+a*v*v+a*u*u-3*a*u*v+u**3+u*v*v+v**3)%R
    f = face((-R,2*R,-4*R),chi)
    g = face((-R,-4*R,8*R),chi)
    vals, zero = [0]*m,[0]*m
    for e in [0,1]:
        for x,y,z in product(range(R),repeat=3):
            a,b,c = 1+x+z,1-e+x+y-z,1+y+z
            key = norm(a,b,c)
            if key%3:
                vals[targets[key]]+=f[(a-2*b+4*c)%11]
            a,b,c = 1+e+x+y+z,x-y,y-z
            key = norm(a,b,c)
            if key%3:
                zero[targets[key]]+=g[(a-2*b+4*c)%11]
    require(not any(zero) and sum(vals)==4 and all(k%2==0 for k in vals),"bins")
    print("PASS bins",R,vals)
    return vals


def interp(d):
    from fractions import Fraction as F
    from math import prod, lcm
    primes = [p for p in range(2, d+2) if all(p % i for i in range(2, p))]
    powers = {1: None}
    for p in primes:
        q = p
        while q <= d+1:
            powers[q] = p
            q *= p
    top = max(powers, key=lambda q: q*(d+2-q))
    size = top*(d+2-top)

    def groups(p, q, m):
        nodes = []
        h = 1
        while h < q:
            nodes.extend(h*a for a in range(1, p*h) if a % p)
            h *= p
        return nodes + list(range(q, m+1, q))

    # Evaluate the obstruction at every available node below the cutoff.
    p = powers[top]
    if p is None:
        require(size == d+1, "dimension obstruction")
    else:
        roots = groups(p, top, size-1)
        require(len(roots) == d, "obstruction degree")
        for n in range(1, size):
            y = F(prod(n-a for a in roots), n**d)
            require(y.numerator % p == 0, "obstruction values")


    def rule(nodes):
        a = [F(0)]*size
        for n in nodes:
            a[n-1] = F(n**d,prod(n-b for b in nodes if b!=n))
        return a

    base = rule(list(range(1,d+2)))
    scale = lcm(*(x.denominator for x in base))
    v = [int(x*scale) for x in base]

    def bezout(a,b):
        if not b:
            return 1,0
        x,y = bezout(b,a%b)
        return y,x-(a//b)*y

    for p in primes:
        h = 1
        while p*h*h <= size:
            h *= p
        nodes = groups(p, h, size)
        require(len(nodes) >= d+1 and max(nodes) <= size, "node range")
        w=rule(nodes[:d+1])
        q=lcm(*(x.denominator for x in w))
        require(q%p, "local weights")
        if scale % p:
            continue
        x,y=bezout(scale,q)
        v=[x*u+y*int(q*t) for u,t in zip(v,w)]
        scale=x*scale+y*q
    require(scale==1,"global weights")
    diff=[x-b for x,b in zip(v,base)]
    for k in range(size-d-1):
        z=diff[k]/(k+1)**d
        for j in range(d+2):
            e=(-1)**j*comb(d+1,j)*(k+j+1)**d
            diff[k+j] -= z*e
            v[k+j] -= round(z)*e
    require(not any(diff),"basis")
    require(all(abs(x)<=(1+2**d)*n**d for n,x in enumerate(v,1)),"size")
    for j in range(d+1):
        require(sum(F(x,n**j) for n,x in enumerate(v,1))==int(j==0),"moment")


def rational_score():
    """Compute the first score by exact products in Z[T]/(T^3+T-1)."""
    from flint import fmpz
    one = (fmpz(1), fmpz(0), fmpz(0))
    theta = (fmpz(0), fmpz(1), fmpz(0))

    def mul(x, y):
        a,b,c = x
        d,e,f = y
        high = b*f+c*e
        return a*d+high, a*e+b*d-high+c*f, a*f+b*e+c*d-c*f

    def sub(x, y):
        return tuple(a-b for a,b in zip(x,y))

    def product_tree(xs):
        while len(xs) > 1:
            xs = [mul(x,y) for x,y in zip(xs[::2], xs[1::2])] + (xs[-1:] if len(xs)%2 else [])
        return xs[0] if xs else one

    def trace(x):
        return 3*x[0]-2*x[2]

    def delta(x):
        return (trace(x)**2-trace(mul(x,x)))//2

    factors = [[mul(theta,theta)], []]
    for t in (1,2):
        for (i,j,k), e in weights(t,43).items():
            z = tuple(map(fmpz, (t+i+j+k, i-j, j-k)))
            factors[e < 0].extend([z]*abs(e))
    A,B = map(product_tree, factors)
    adj = sub(mul(B,B), tuple(trace(B)*x for x in B))
    adj = (adj[0]+delta(B), adj[1], adj[2])
    norm, b, c = mul(B,adj)
    require(norm and b == c == 0, "adjugate")
    C = [(2,0,0), (0,-1,0)]
    for _ in range(22):
        C.append(sub(mul(C[1], C[-1]), C[-2]))
    num = delta(mul(sub(mul(C[22],A), mul(C[23],B)), adj))
    den = norm**2*delta(C[23])
    require(abs(num)*1000 < den and num*10**12//den == 126781, "rational test")
    print("PASS exact score", num.bit_length(), den.bit_length(), int(num*10**12//den))


def lagrange(nodes):
    d = len(nodes)-1
    return {n: Fraction(n**d, prod(n-b for b in nodes if n != b)) for n in nodes}


def bezout(a, b):
    x, y, u, v = 1, 0, 0, 1
    while b:
        q, r = divmod(a, b)
        a, b = b, r
        x, y, u, v = u, v, x-q*u, y-q*v
    return x, y


def local_rule(d, p):
    I = range(d, 4*d+1)
    nodes = []
    q = 1
    while len(nodes) <= d:
        a = next(a for a in I if a % q == 0 and a % (q*p) != 0)
        seen = set()
        for b in I:
            if b % p and b % (p*q) not in seen:
                nodes.append(a*b)
                seen.add(b % (p*q))
                if len(nodes) == d+1:
                    break
        q *= p
    require(len(set(nodes)) == d+1, ("distinct nodes", d, p))
    w = lagrange(nodes)
    divisor = lcm(*(x.denominator for x in w.values()))
    require(divisor % p != 0, ("local denominators", d, p))
    return divisor, w


def check_grid(d):
    I = range(d, 4*d+1)
    S = sorted({a*b for a in I for b in I})
    base = lagrange([d*b for b in range(d, 2*d+1)])
    scale = factorial(d)
    m = {n: int(scale*base.get(n, 0)) for n in S}
    require(all(m[n] == scale*base.get(n, 0) for n in S), "base denominators")
    for p in range(2, d+1):
        if any(p % j == 0 for j in range(2, isqrt(p)+1)):
            continue
        divisor, w = local_rule(d, p)
        x, y = bezout(scale, divisor)
        m = {n: x*m[n]+y*int(divisor*w.get(n, 0)) for n in S}
        scale = gcd(scale, divisor)
    require(scale == 1, ("integral rule", d))

    # Integer moves on the m coordinates. Any D+1 coordinates can be
    # dropped for solving since the remaining kernel projection is injective.
    moves = [{a*(b+j): (-1)**j*comb(d+1, j)*(b+j)**d for j in range(d+2)}
             for a in I for b in range(d, 3*d)]
    rank = len(S)-d-1
    rows = S[:rank]
    mod = 1000003
    reduced, observed = nmod_mat(
        [[col.get(n, 0) % mod for col in moves] for n in rows], mod).rref()
    require(observed == rank, ("span", d, observed, rank))
    selected = []
    k = 0
    for i in range(rank):
        while int(reduced[i, k]) == 0:
            k += 1
        selected.append(moves[k])
        k += 1
    factor = factorial(d)
    matrix = fmpz_mat([[col.get(n, 0) for col in selected] for n in rows])
    rhs = fmpz_mat([[int(factor*(m[n]-base.get(n, 0)))] for n in rows])
    coeff = matrix.solve(rhs)
    check = {n: m[n]-base.get(n, 0) for n in S}
    for i, col in enumerate(selected):
        c = coeff[i, 0]
        u = Fraction(int(c.numerator), factor*int(c.denominator))
        z = round(u)
        for n, value in col.items():
            check[n] -= value*u
            m[n] -= value*z
    require(not any(check.values()), ("exact kernel expansion", d))
    require(all(abs(m[n])*d**d <= 4*(2*n)**d for n in S), ("coefficient bound", d))
    for j in range(d+1):
        require(sum(Fraction(m[n], n**j) for n in S) == int(j == 0), ("moment", d, j))
    print("PASS grid", d, "nodes", len(S), "rank", rank,
          "largest exponent in bits", max(abs(x).bit_length() for x in m.values()), flush=True)


@lru_cache(None)
def vp(p, n):
    if n == 0:
        raise ArithmeticError("zero argument")
    result = 0
    while n % p == 0:
        n //= p
        result += 1
    return result


@lru_cache(None)
def vandermonde(p, nodes):
    return sum(vp(p, x-y) for x, y in combinations(nodes, 2))


@lru_cache(None)
def shell(p, units):
    return [min(vandermonde(p, subset) for subset in combinations(units, k))
            for k in range(len(units)+1)]


def capacity(p, S, e):
    groups = {}
    for n in S:
        s = vp(p, n)
        groups.setdefault(s, []).append(n//p**s)
    counts = {}
    for s in sorted(groups):
        cost = shell(p, tuple(groups[s]))
        budget = e + sum((s-r)*k for r, k in counts.items())
        counts[s] = next((k for k in range(len(cost)-1)
                          if cost[k+1]-cost[k] > budget), len(cost)-1)
    return sum(counts.values())


def determinant_thresholds(p, S):
    # The first list of valuations concerns all (D+1)-column minors.
    # The second concerns those that include the target column at zero.
    values = [[(vandermonde(p, A), sum(vp(p, n) for n in A))
               for A in combinations(S, j)] for j in range(len(S)+1)]
    def val(j, d):
        return min(a-d*b for a, b in values[j])
    return [max(0, val(d+1, d)-val(d, d)) for d in range(len(S))]


def check(S, primes):
    ntests = 0
    for p in primes:
        for d, e in enumerate(determinant_thresholds(p, S)):
            if capacity(p, S, e) <= d or (e > 0 and capacity(p, S, e-1) > d):
                raise ArithmeticError(("capacity", p, S, d, e))
            ntests += 1
    return ntests


def check_all_supports():
    total = sum(check(S, [2,3,5,7]) for k in range(1,11)
                for S in combinations(range(1,11), k))
    print("PASS support-prime-degree checks on all nonempty subsets of 1..10", total)
    for S in [(1, 7, 9, 17, 81, 99, 121, 177, 251),
              (9, 27, 45, 54, 75, 90, 99, 243, 244, 729),
              (1, 1024, 1026, 2050, 4096, 4098, 8209)]:
        check(S, [2,3,5,7,11,13,17,19])
    print("PASS three nonconsecutive supports with large prime powers")


def main():
    check_all_supports()
    ctx.prec = 256
    require(face((-1,2,-4),chi)[3] == face((-1,2,-4),chi)[5] == 1,"fill")
    require(face(steps,chi)[1] + face(steps,chi)[2] == 0,"triangle")
    for v in range(3):
        print("PASS integral leaves",v,len(list(leaves(v))))
    for v in (1,2):
        local(v,1)
    small,big = bins(9),bins(27)
    require(small==[-12,26,-10] and small==[sum(big[k::3]) for k in range(3)],"lift")
    for d in range(1,25):
        interp(d)
    print("PASS exact minimum and integer rules in degrees 1 through 24.")
    rational_score()
    for d in range(1,13):
        check_grid(d)
    r,t = root()
    b0 = t+t*t
    unit = (b0+(-2-t).sqrt())/2
    if abs(unit) < 1:
        unit = b0-unit
    require(abs(unit)**22 > 400, "complex growth")
    require(2112*14**2*16**14*factorial(14)*10**5 < 81*12*(64*14)**12, "first tail")
    target = 2*lambert(t)
    u = [(1+x, 1-x+x*x, 1-x*x) for x in (r,t)]
    for steps_ in u:
        rotated = [x*acb(1, arb(1)/6) for x in steps_]
        require(max(abs(x) for x in rotated) < 6*min(x.real for x in rotated), "steps")
    for n in (10,21,32,43):
        z = [2*r.log(), 2*t.log()]
        for start in (1,2):
            c = weights(start,n)
            for (i,j,k),weight in c.items():
                if weight:
                    for m,(a,b,d) in enumerate(u):
                        z[m] += weight * (start + i*a+j*b+k*d).log()
        if n==43:
            require(abs(z[0])<arb(12)/1000 and abs(z[1]-target)<arb(4)/10000,"base products")
        print("N",n,"log errors",float(abs(z[0])),float(abs(z[1]-target)))


if __name__ == "__main__":
    main()
