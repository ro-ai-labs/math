"""Reproduce the four toy CM Fourier tests. Run with Python 3 and python-flint 0.9.

From the repository root, PYTHONPATH=.pylibs python3 -B research/cm_lift_spectrum.py
uses the bundled library. The default replays the original independent draws.
Pass --fresh to repeat the experiment with new draws.

For each curve let F(0)=0. Else F(k) is exp(2*pi*i*q_p(t(kG)/t(G))/p),
where t=-x/y on the prime-to-p torsion lift modulo p^2 and q_p is the
Fermat quotient. Measure D, the largest normalized grid peak over eight
random length-M progressions, each padded to 4M for the DFT.

For a fixed maximizing group frequency r, the average of
F(a+jb)*exp(-2*pi*i*r*(a+jb)/n) has mean c_r and variance <= 1/M.
Distinct indices are pairwise independent for independent uniform a,b mod n.
Thus the chance all eight averages miss c_r by >= 2/sqrt(M) is <= 4^-8.
The absolute value of each average is at most the continuous peak for its
progression. After centering frequencies, the real projection at that peak
has derivative zero and second derivative bounded by ((M-1)/2)^2 times the
peak by Bernstein's inequality (double the angle for integral frequencies).
Taylor at a grid point within pi/(4M) gives continuous peak <= D/(1-pi^2/128).
So the reported upper limits jointly cover the four maxima with failure
probability <= 4*4^-8 under the sampling model. Replaying a draw adds no
confidence. The ball arithmetic bounds the numerical error separately.
"""
import argparse
from math import isqrt, prod
from secrets import randbelow

from flint import acb, arb, ctx, fmpz


M = 65536
REPEATS = 8


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def verify_index_six(base, prime, factors):
    require(fmpz(prime).is_prime() and prod(factors) == prime - 1, "bad factorization")
    degree = (prime - 1) // 6
    require(pow(base, degree, prime) == 1, "wrong order")
    for q in set(factors):
        require(fmpz(q).is_prime(), "composite factor")
        if degree % q == 0:
            require(pow(base, degree // q, prime) != 1, "order is smaller")


def check_orders():
    p = 2**256 - 2**32 - 977
    n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
    verify_index_six(p, n, [2] * 6 + [
        3, 149, 631, 107361793816595537, 174723607534414371449,
        341948486974166000522343609283189,
    ])
    verify_index_six(n, p, [
        2, 3, 7, 13441,
        205115282021455665897114700593932402728804164701536103180137503955397371,
    ])
    # A nonidentity point of prime order p plus Hasse certifies the partner.
    y = 5647885500061325675748484062311156374277086380342947163834798608016077912256
    verify_group(n, p, (1, y))


def add(P, Q, modulus):
    # Over p^2 we only add points in a subgroup with injective reduction,
    # except while multiplying the initial lift by p. That multiplication
    # never encounters a nonidentity point in the reduction kernel here.
    if P is None or Q is None:
        return P if Q is None else Q
    x, y = P
    u, v = Q
    if u == x:
        if (v + y) % modulus == 0:
            return None
        require(y == v, "unexpected point in formal kernel")
        slope = (3*x*x * pow(2*y, -1, modulus)) % modulus
    else:
        slope = ((v-y) * pow(u-x, -1, modulus)) % modulus
    X = (slope*slope - x - u) % modulus
    return X, (slope*(x-X) - y) % modulus


def multiply(k, P, modulus):
    R = None
    while k:
        if k & 1:
            R = add(R, P, modulus)
        k >>= 1
        P = add(P, P, modulus)
    return R


def verify_group(p, n, G):
    x, y = G
    require(fmpz(p).is_prime() and fmpz(n).is_prime(), "nonprime parameter")
    require((y*y - x**3 - 7) % p == 0, "off curve")
    require(multiply(n, G, p) is None, "wrong point order")
    require(2*n > p + 1 + isqrt(4*p), "Hasse cannot certify group order")


def lift_generator(p, n, y):
    verify_group(p, n, (1, y))
    verify_index_six(p, n, [int(q) for q, e in fmpz(n-1).factor() for _ in range(e)])
    mod = p*p
    Y = (y - (y*y-8)*pow(2*y, -1, mod)) % mod
    W = multiply(p, (1, Y), mod)
    G = multiply(pow(p, -1, n), W, mod)
    X, Y = G
    require((X % p, Y % p) == (1, y), "bad reduction")
    require((Y*Y - X**3 - 7) % mod == 0 and multiply(n, G, mod) is None, "bad lift")
    return G


def quotient(P, p):
    x, y = P
    mod = p*p
    t = (-x * pow(y, -1, mod)) % mod
    w = pow(t, p-1, mod) - 1
    require(w % p == 0, "parameter is not a unit")
    return w // p


def grid_peak(p, n, G, a, b):
    mod = p*p
    P, H = multiply(a, G, mod), multiply(b, G, mod)
    offset = quotient(G, p)
    values = []
    for _ in range(M):
        if P is None:
            values.append(acb(0))
        else:
            q = (quotient(P, p) - offset) % p
            values.append(acb(arb(2*q)/p).exp_pi_i())
        P = add(P, H, mod)
    require(P == multiply((a + M*b) % n, G, mod), "progression failed")
    spectrum = acb.dft(values + [acb(0)]*(3*M))
    return max(z.abs_upper() for z in spectrum) / M


# Each row holds p, n, y for G=(1,y), optional reverse certificate, peak, draws.
RUNS = [
    (4294896103, 4294782031, 450955912, None, "0.016653582394316", [
        (3776857397, 3898866595),
        (357424838, 2582699288),
        (1182832450, 3766523909),
        (1807884715, 4232587944),
        (3298987614, 3581772942),
        (567098007, 3316802784),
        (1203211246, 2066642982),
        (2134423709, 1790490981),
    ]),
    (281474976505543, 281474942955331, 110620498900455, None, "0.015925850036630", [
        (22382685896895, 119131296775095),
        (211835219213033, 165934116533785),
        (57263404627602, 276665789413117),
        (274603378191167, 141678544672631),
        (178563982995828, 193591312634284),
        (70422416192961, 128618857135663),
        (116185848582667, 195117474293487),
        (52428881258786, 85576384484478),
    ]),
    (4293141679, 4293058801, 265991579, (1, 1623914985), "0.014411819179938", [
        (1792291363, 2795037442),
        (4199497556, 919672151),
        (3149640769, 1518453010),
        (3680245329, 2291730118),
        (796670056, 1599873288),
        (2224535813, 3620736558),
        (1721931291, 602578712),
        (1902128126, 3422525478),
    ]),
    (281474969269327, 281474959233877, 20911817659503, (4, 14560001542734), "0.015650817117707", [
        (158420564299773, 28698027058069),
        (279948495369514, 222576289405308),
        (279414674799040, 114585544599277),
        (23169040381911, 49695808112415),
        (148114162356096, 237562835791039),
        (244488211239341, 125202744245631),
        (258006255060525, 251535655370098),
        (157434730323600, 38410965039091),
    ]),
]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fresh", action="store_true", help="generate new draws")
    fresh = parser.parse_args().fresh
    ctx.prec = 80
    check_orders()
    for p, n, y, reverse, reference, pairs in RUNS:
        G = lift_generator(p, n, y)
        if reverse is not None:
            verify_group(n, p, reverse)
            factors = [int(q) for q, e in fmpz(p-1).factor() for _ in range(e)]
            verify_index_six(n, p, factors)
        if fresh:
            pairs = [(randbelow(n), randbelow(n)) for _ in range(REPEATS)]
        require(len(pairs) == REPEATS and M < n, "bad sampling parameters")
        print(f"p={p} n={n} G=(1,{y})", flush=True)
        peaks = []
        for a, b in pairs:
            require(0 <= a < n and 0 <= b < n, "invalid draw")
            peak = grid_peak(p, n, G, a, b)
            peaks.append(peak)
            print(a, b, peak, flush=True)
        D = max(peaks)
        if not fresh:
            require(abs(D - arb(reference)) < arb("1e-14"), "replay mismatch")
        bound = D / (1 - arb.pi()**2 / 128) + arb(2) / isqrt(M)
        print(f"Grid maximum {D}  Statistical upper limit {bound}", flush=True)


if __name__ == "__main__":
    main()
