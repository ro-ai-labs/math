#!/usr/bin/env python3
"""Certify small pairs of discriminants -d and -4d by norm and trace.

Requires python-flint 0.9.0. Run python3 -BO verify_cm_duplicate.py.
The singleton factor has a prime dividing its norm, but neither its
trace nor the norm of the repeated order. No primality test is needed.
"""

from flint import fmpz, fmpz_poly


def require(condition, detail):
    if not condition:
        raise ArithmeticError(detail)


def witness(d, singleton, repeated):
    norm = abs(singleton[0])
    trace = -singleton[singleton.degree()-1]
    forbidden = trace*repeated[0]
    require(norm > 1, ("norm", d))
    bad = norm.gcd(forbidden)
    while True:
        enlarged = norm.gcd(bad*bad)
        if enlarged == bad:
            break
        bad = enlarged
    good = norm // bad
    require(good > 1 and norm % good == 0 and good.gcd(forbidden) == 1,
            ("no witness", d))
    return good


def main():
    for d in range(15, 625, 8):
        F, G = [fmpz_poly.hilbert_class_poly(-u) for u in (d, 4*d)]
        require(any(fmpz(p).is_prime() and not F[0] % p
                    and (F[1]*G[0]) % p for p in range(2, 252)), ("simple root", d))
    print("PASS 77 simple-root tests")
    count = 0
    for d in range(15, 8192, 8):
        x = fmpz_poly.hilbert_class_poly(-d)
        y = fmpz_poly.hilbert_class_poly(-4*d)
        require(x.degree() == y.degree() >= 2 and x[x.degree()] == y[y.degree()] == 1,
                ("class polynomials", d))
        witness(d, x, y)
        witness(4*d, y, x)
        count += 2
    require(count == 2046, ("coverage", count))
    print("PASS", count, "singleton norm witnesses for 15 <= d < 8192, d = 7 mod 8")


if __name__ == "__main__":
    main()
