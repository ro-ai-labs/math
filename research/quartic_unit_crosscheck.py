"""Cross-check the signed unit side of Paper 18, Theorem 8.1.

Use only the monic quartics, unit coefficients, and signs from the original
experiment. Arithmetic below uses integer polynomials, Teichmuller digits
for Frobenius, and a power limit for logarithms. It never calls ExactQ81,
a series logarithm, or the period evaluator.
"""
from itertools import product
import json
from pathlib import Path
from runpy import run_path

from quartic_unit_predictions import BENCHMARKS, VERIFIER


def target(cfg, sign, k):
    # The log quotient needs k guard digits. Allow one further digit to
    # remove the uniformizer of the chosen numerator.
    modulus = 3**(2*k+1)
    poly = cfg["poly"][::-1]
    one = (1, 0, 0, 0)

    def mul(x, y):
        c = [0]*7
        for i, a in enumerate(x):
            for j, b in enumerate(y):
                c[i+j] += a*b
        for d in (6, 5, 4):
            for i in range(4):
                c[d-4+i] -= c[d]*poly[i]
        return tuple(v % modulus for v in c[:4])

    def power(x, n):
        out = one
        while n:
            if n & 1:
                out = mul(out, x)
            x = mul(x, x)
            n //= 2
        return out

    def teich(x):
        # q=81. Raising the principal-unit part to q^k kills it mod 3^(2k+1).
        return power(tuple(c % 3 for c in x), 81**k)

    def frobenius(x):
        result = [0]*4
        for digit in range(k):
            t = teich(x)
            x = tuple((a-b)//3 for a, b in zip(x, t))
            result = [a + 3**digit*b for a, b in zip(result, power(t, 3))]
        return result

    i = teich(next(r for r in product(range(3), repeat=4)
                   if tuple(a % 3 for a in mul(r, r)) == (2, 0, 0, 0)))
    if mul(i, i) != (modulus-1, 0, 0, 0):
        raise ArithmeticError("Teichmuller root verification failed")
    bi = mul(cfg["B_u"], i)
    num, den = [tuple((a+s*b) % modulus for a, b in zip(cfg["A_u"], bi))
                for s in (1, -1)]
    if any(v % 3 for v in num):
        num, den = den, num
    if any(v % 3 for v in num) or not any(v % 9 for v in num):
        raise ArithmeticError("Unexpected numerator valuation")
    inverse = power(den, 80*3**(2*k)-1)
    if mul(den, inverse) != one:
        raise ArithmeticError("Denominator inversion failed")
    x = mul(tuple(v//3 for v in num), inverse)
    # z = x^(80*3^k) - 1 is in 3^(k+1). Every nonlinear term of
    # log(1+z) vanishes mod 3^(2k), so z/(80*3^k) gives log x mod 3^k.
    z = tuple(a-b for a, b in zip(power(x, 80*3**k), one))
    if any(v % 3**(k+1) for v in z):
        raise ArithmeticError("Principal-unit power has insufficient valuation")
    log = [(v//3**k * pow(80, -1, 3**k)) % 3**k for v in z]
    return [8*sign*(a-b) % 3**k for a, b in zip(log, frobenius(log))]


if __name__ == "__main__":
    path = Path(__file__).with_name("quartic_unit_targets_mod_177147.json")
    expected = json.loads(path.read_text())
    for cfg in run_path(str(VERIFIER))["BENCHMARK_FIELDS"]:
        tag = cfg["tag"]
        result = target(cfg, BENCHMARKS[tag][0], 11)
        if result != expected[tag]:
            raise ArithmeticError(f"{tag}: {result} differs from unit prediction")
        print(tag, result)
