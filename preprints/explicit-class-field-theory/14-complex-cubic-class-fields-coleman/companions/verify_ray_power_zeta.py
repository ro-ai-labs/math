"""Finite checks for the cyclic resolvent test. Uses only Python integers."""
from fractions import Fraction
from math import factorial, gcd


def require(test, label):
    if not test:
        raise ArithmeticError(label)


def basis(h, i=0, x=1):
    a = [0]*h
    a[i % h] = x
    return a


def shift(a, i):
    return [a[(k-i) % len(a)] for k in range(len(a))]


def scale(a, x):
    return [x*y for y in a]


def add(a, b):
    return [x+y for x, y in zip(a, b)]


def distance(a, b):
    return sum(abs(x-y) for x, y in zip(a, b))


def mul(a, b, mod=0):
    h = len(a)
    out = [0]*h
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    out[(i+j) % h] += x*y
    if mod:
        out = [x % mod for x in out]
    return out


def power(a, n, mod=0):
    out = basis(len(a))
    while n:
        if n & 1:
            out = mul(out, a, mod)
        n //= 2
        if n:
            a = mul(a, a, mod)
    return out


def adams(a, v):
    h = len(a)
    require(gcd(h, v) == 1, "unit Adams operator")
    out = [0]*h
    for i, x in enumerate(a):
        out[i*v % h] = x
    return out


def limits(h, M):
    H = h*(2*M)**h
    return H, 2*(h*H)**h


def input_box(U, M, c, j=0):
    h = len(U)
    require(2*c % h == 0 and sum(map(abs, U)) <= (2*M)**h, "input parameters")
    center = basis(h, c*(h//2), M**h)
    require(64*h*2**j*distance(U, center) <= M**h, "input near C^h")


def reduced_power(U, M, q):
    h = len(U)
    v = q % h
    require(q > limits(h, M)[1] and gcd(q, h) == 1, "norm cutoff")
    return scale(power(U, 1+(q-v)//h, q), h)


def labels(U, M, c, q, residue):
    h = len(U)
    H, P = limits(h, M)
    v = q % h
    m = h+1-v
    center = basis(h, c*(m//2), h*M**m)
    require(P < q and 2*H < q, "unique centered lifts")
    out = []
    for g in range(h):
        T = [(x+q//2) % q-q//2 for x in shift(residue, -g*v)]
        if max(map(abs, T)) > H or distance(T, center) > M**m:
            continue
        target = scale(mul(power(U, h-v), adams(U, v)), h**h)
        require(power(T, h) == target, "exact power after lifting")
        out.append(g)
    require(len(out) <= 1, "unique label")
    return out


def certified_prime(a, b, k, w):
    # q = 1 + k a^b. Every prime divisor l has a^b dividing l-1.
    require(a in (2, 3) and b > 0 and k > 0, "prime power certificate")
    A = a**b
    q = 1+k*A
    z = pow(w, (q-1)//a, q)
    require(A*A > q and gcd(z-1, q) == 1 and pow(z, a, q) == 1, "primality")
    return q


def small_prime(n):
    return n >= 2 and all(n % k for k in range(2, n) if k*k <= n)


def full_quadratic_test():
    # The individual modulus is 8, including the real sign.
    h, M = 2, 1
    require(limits(h, M)[1] == 512, "quadratic bound")
    primes = (523, 557)
    require(all(small_prime(q) for q in primes), "small primes")
    a, b = primes
    require({x % 8 for x in (1, a, b, a*b)} == {1, 3, 5, 7}, "ray generators")
    for c in (0, 1):
        U = basis(2, c)
        input_box(U, M, c)
        for q in primes:
            require(labels(U, M, c, q, reduced_power(U, M, q)) ==
                    [c*((q-1)//2) % 2], "quadratic test")


def cyc_mul(a, b):
    # Integers in Q(zeta_p) as p coefficients with last coefficient zero.
    c = mul(a, b)
    return [x-c[-1] for x in c]


def cyc_conv(a, b):
    h, p = len(a), len(a[0])
    c = [[0]*p for _ in range(h)]
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            k = (i+j) % h
            c[k] = add(c[k], cyc_mul(x, y))
    return c


def check_pi():
    """Machin's formula and alternating series isolate the rational angle used below."""
    def atan(x, length):
        return sum(Fraction((-1)**i, (2*i+1)*x**(2*i+1)) for i in range(length))

    lower = 16*atan(5, 14)-4*atan(239, 15)
    upper = 16*atan(5, 15)-4*atan(239, 14)
    require(3141592653589793 < lower*10**15 < upper*10**15 < 3141592653589794,
            "rational pi enclosure")
    require(7**65*10**20 < factorial(65), "exponential Taylor remainder")


def check_branch(Y, M, c):
    """Enclose W at the designated embedding by rational Taylor approximation."""
    h, p = len(Y), len(Y[0])
    S = 10**14
    roots = []
    for m in range(p):
        x = Fraction(2*m*3141592653589793, p*10**15)
        re, im, term = Fraction(1), Fraction(0), Fraction(1)
        for k in range(1, 65):
            term *= x/k
            if k % 2:
                im += (-1)**(k//2)*term
            else:
                re += (-1)**(k//2)*term
        # Each component has error below 2 units after scaling and flooring.
        roots.append((int(re*S//1), int(im*S//1)))
    error = 0
    for i, a in enumerate(Y):
        u = sum(z*b[0] for z, b in zip(a, roots))
        v = sum(z*b[1] for z, b in zip(a, roots))
        real = M*S*((i == 0)+(i == c))//2
        imag = M*S*((i == 0)-(i == c))//2
        error += abs(u-real)+abs(v-imag)+4*sum(map(abs, a))
    require(16*h*error < M*S, "the example orbit is the chosen root")


def orbit_input(h, p, generator, coefs, M, c):
    """Compute U from a known orbit. The local test receives only U, M and c."""
    require(small_prime(p) and (p-1) % h == 0, "example conductor")
    require(len({pow(generator, i, p) for i in range(p-1)}) == p-1, "primitive residue")
    periods = [[pow(generator, i+h*l, p) for l in range((p-1)//h)] for i in range(h)]
    Y = []
    for i in range(h):
        y = [0]*p
        for a, b in enumerate(coefs):
            for m in periods[(a-i) % h]:
                y[m] = b
        Y.append(y)
    # Check the orbit convention by applying the generator to every coefficient.
    for i in range(h):
        require(adams(Y[i], generator) == Y[(i-1) % h], "arithmetic orientation")
    check_branch(Y, M, c)
    U = Y
    for _ in range(h-1):
        U = cyc_conv(U, Y)
    require(all(not any(a[1:]) for a in U), "rational array power")
    return [a[0] for a in U]


# h, example conductor p, generator, stage j, period coefficients of y,
# prime power base and exponent, pairs (k,w) for the primality certificates.
EXAMPLES = (
    (2, 5, 2, 11, (-1159277, -3035027), 3, 62, ((14, 2),)),
    (3, 7, 3, 5, (-6352, -32072, -20625), 2, 163, ((309, 5), (179, 3))),
    (4, 5, 2, 12, (872662, -4097774, -5509770, -8042334),
     3, 264, ((516, 2), (1018, 3))),
    (8, 17, 3, 16, (-34121125, -280063016, -1001977013, -934896716,
                    -458667966, -643569516, -131876255, -809795688),
     3, 1364, ((78208, 2), (95402, 2), (206348, 2), (68966, 2))),
)


def check_example(row):
    h, p, t, j, coefs, a, b, certificates = row
    M = (2 if h % 2 == 0 else 3)**(2*j)
    c = ((p-1)//2) % h
    U = orbit_input(h, p, t, coefs, M, c)
    input_box(U, M, c, j)
    primes = [certified_prime(a, b, k, w) for k, w in certificates]
    require({q % h for q in primes} == {v for v in range(1, h) if gcd(v, h) == 1},
            "all residue types")
    for q in primes:
        g = next(i for i in range(p-1) if pow(t, i, p) == q % p) % h
        r = reduced_power(U, M, q)
        require(labels(U, M, c, q, r) == [g], "orbit label")
        for k in range(1, h):
            if gcd(h, k) == 1:
                V = adams(U, k)
                input_box(V, M, c, j)
                require(labels(V, M, c, q, adams(r, k)) == [g*k % h], "relabelled array")
        if h % 2 == 0:
            s = h//2
            V = shift(U, s*s)
            input_box(V, M, (s+c) % h, j)
            if V != U:
                r = reduced_power(V, M, q)
            require(labels(V, M, (s+c) % h, q, r) == [(g+s*((q-1)//2)) % h],
                    "conjugation twist")
        if h == 8:
            V = basis(8, x=9800**4)
            input_box(V, 99, 0)
            target = [0] if q % 8 in (1, 7) else []
            require(labels(V, 99, 0, q, reduced_power(V, 99, q)) == target,
                    "dyadic negative control")
        if h == 4:
            V = basis(4)
            for s in (0, 2):
                input_box(V, 1, s)
                require(labels(V, 1, s, q, reduced_power(V, 1, q)) == [s*((q-1)//2) % 4],
                        "same input, two real choices")
    print("PASS h=%d, all %d residue types, prime bits %d to %d." %
          (h, len(primes), min(primes).bit_length(), max(primes).bit_length()))


def check_bounds():
    # Every old array has to remain admissible at every later test prime.
    oldP = oldt = 0
    for j in range(2, 25):
        P = t = 0
        for h in range(2, j+1):
            ell = next(a for a in range(2, h+1) if h % a == 0)
            M = ell**(2*j)
            H, p = limits(h, M)
            P = max(P, p)
            require(2*H < p and (2*M)**(h*h) < p and h < p, "local bounds")
            e = h*sum(gcd(k, h) == 1 for k in range(1, h+1))
            t = max(t, 1+2*(e.bit_length()-1))
            for l in range(2, h+1):
                if not small_prime(l):
                    continue
                x, v = e, 0
                while x % l == 0:
                    x //= l
                    v += 1
                for ram in (1, 2, 3, 8):
                    require(2*ram*v+1 <= ram*t, "ramified local cutoff")
        require(P >= oldP and t >= oldt, "nested cutoffs")
        oldP, oldt = P, t


def main():
    check_pi()
    check_bounds()
    full_quadratic_test()
    print("PASS stage bounds through 24 and both complete quadratic certificates.")
    for row in EXAMPLES:
        check_example(row)
    print("PASS branches, automorphisms, real twists, exact lifts and dyadic negative control.")


if __name__ == "__main__":
    main()
