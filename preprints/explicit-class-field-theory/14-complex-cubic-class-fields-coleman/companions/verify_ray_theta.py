"""Rigorous theta extraction on the first sign mode, using python-flint."""
from functools import lru_cache
from math import gcd
from flint import acb, arb, ctx


def check(ok, *where):
    if not ok:
        raise ArithmeticError(where)


def kernel(F, k, m):
    # The cyclic inverse is only a guess for a finite Laurent polynomial.
    # Prove accuracy with a noncyclic convolution residual including tails.
    q = (-arb.pi()/F).exp()
    g = {n: q**(n*n) for n in range(-k, k+1)}
    v = [arb(0)]*(2*m+1)
    for n, x in g.items():
        v[n] = x
    inv = acb.dft([1/x for x in acb.dft(v)], inverse=True)
    r = {n: inv[n].real.mid() for n in range(-m, m+1)}
    size = sum((1+abs(n))*abs(x) for n, x in r.items())
    h = {n: arb(0) for n in range(-m-k, m+k+1)}
    for n, x in r.items():
        for j, y in g.items():
            h[n+j] += x*y
    err = sum((1+abs(n))*abs(x-int(n == 0)) for n, x in h.items())
    check(2*(k+3)*q**(2*k+3) < k+2, "tail ratio")
    tail = 4*(k+2)*q**((k+1)**2)
    delta = (err + tail*size).upper()
    check(delta < arb("1e-39"), "weighted residual", F, delta)
    check(size*delta/(1-delta) < arb("1e-35"), "inverse", F)
    print("scale 1/%s, residual < %s" % (F, delta))
    return h, ((F+1)*(2*delta+delta*delta)).upper()


@lru_cache(None)
def correction(m):
    # Extra multiplier for an odd prime p is (p-chi_{-4}(p))/(p-1).
    z = arb(1)
    while m % 2 == 0:
        m //= 2
    p = 3
    while m > 1:
        if m % p == 0:
            if p % 4 == 3:
                z *= arb(p+1)/(p-1)
            while m % p == 0:
                m //= p
        p += 2
    return z


def evaluate(F, t, h, bound, goal):
    # D at (1,t/F), after finite regrouping in the two coordinates.
    s0 = s1 = arb(0)
    for a, x in h.items():
        b = F+a
        if b <= 0 or b % 4:
            continue
        row0 = row1 = arb(0)
        for j, y in h.items():
            d = gcd(b, t+j)
            m = b//d
            if m % 4:
                continue
            u = y if (t+j)//d % 4 == 1 else -y
            row0 += u
            row1 += u*correction(m)
        s0 += x*row0
        s1 += x*row1
    for z, target in zip((s0, s1), goal):
        ball = z+arb(0, bound)
        check(ball.contains(target) and abs(ball-target) < arb("1e-35"),
              "extraction", F, t, ball, target)
    print("PASS scale 1/%d, t=%d, s=0,1" % (F, t), goal)


def main():
    ctx.prec = 320
    h, err = kernel(4, 24, 144)
    evaluate(4, 1, h, err, (1, 1))
    h, err = kernel(12, 44, 432)
    for t, goal in [(3, (1, 1)), (1, (1, 2)), (5, (1, 2)), (9, (-1, -1))]:
        evaluate(12, t, h, err, goal)
    print("PASS all 10 theta enclosures, absolute error below 1e-35")


if __name__ == "__main__":
    main()
