"""Finite checks for the random quotient in prime_windings.tex.

Uses python-flint and the existing balanced generator and residue checks.
No truncation test here infers absolute continuity of a limiting law.
"""

from collections import Counter
from fractions import Fraction

from flint import arb, ctx

from verify_angular_nonvanishing import periods
from verify_lambert_continuation import residue
from verify_lambert_ideals import (
    backward, character, coordinates, forward, generators, ideal_counts,
    require, root,
)


def coefficients(length):
    r = root()
    tau, sigma, _ = periods()
    J = 120
    err = arb(0, 128*r**(J+1)/(1-r))
    rows = list(generators(r, length))
    counts = Counter(n for n, _ in rows)
    top = length**3
    require(ideal_counts(top) == [counts[i] for i in range(top+1)], "ideal counts")

    def kernel(v, eta):
        d, l, h = coordinates(v)
        require(character(d) == eta, "unit invariance")
        return (1/(d*(l+d*tau)*(h+d*sigma))).real

    a = [Fraction(0)]*(top+1)
    b = [arb(0) for _ in range(top+1)]
    for n, v in rows:
        eta = character(coordinates(v)[0])
        if n % 3 and eta:
            a[n] += Fraction(eta, n)
            left = right = v
            total = kernel(v, eta)
            for _ in range(J):
                left, right = forward(left), backward(right)
                total += kernel(left, eta)+kernel(right, eta)
            b[n] -= eta*(total+err)/arb(31).sqrt()
    require(a[1] == 1, "Hecke normalization")
    # Triangular solution of a*c = b with a[1] = 1.
    c = b.copy()
    for j in range(1, top+1):
        for k in range(2, top//j+1):
            c[j*k] -= c[j]*a[k].numerator/a[k].denominator
    return a, b, c


if __name__ == "__main__":
    ctx.prec = 256
    residue()
    a, b, c = coefficients(6)
    require(ideal_counts(17) == [0, 1, 0, 1, 0, 0, 0, 0, 1, 2, 0, 1, 0, 1, 0, 0, 0, 1],
            "small norms")
    require(a[8] == Fraction(-1, 8) and a[11] == 0 and
            a[13] == Fraction(-1, 13) and a[17] == Fraction(1, 17), "small a")
    require(arb("-0.112") < c[13] < arb("-0.111") and
            arb("0.381") < c[17] < arb("0.382"), "independent phases")
    require(all(abs(c[i]) < arb(10)**-17 for i in range(1, len(a))
                if i % 2 == 0 or i % 5 == 0), "inert cancellation")
    print("PASS first active primes", c[13], c[17])
    print("PASS inert cancellation through norm", len(c)-1)
