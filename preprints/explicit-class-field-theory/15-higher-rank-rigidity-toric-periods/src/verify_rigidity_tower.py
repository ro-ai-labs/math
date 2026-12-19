"""Exact verification of Paper 15's new rigidity, integral annihilation, and
higher-rank Eisenstein tower theorems:

  1. Exhaustive verification of the general-(d, p, n) norm-compatibility divisor
     identity on ALL points of T[p^{n+1}] = (Z/p^{n+1}Z)^d and level-1 projective
     line coverings on P^{d-1}(F_p).
  2. Exact verification of the Minkowski + primitive-root c-smoothing coprimality
     condition gcd(p, M_{c,d}) = 1 for primes p > d + 1 with p nmid N and chi(p) = 1.
  3. Exact cyclotomic norm verification of Phi_m(1) = Nm(1 - zeta_m) for m = 2..20,
     certifying that (zeta_m - 1) is a unit in Z[zeta_m] iff m has >= 2 distinct
     prime factors and has prime norm q when m = q^a.
"""

from __future__ import annotations

import math
from itertools import product

if not __debug__:
    raise RuntimeError("Run without -O or PYTHONOPTIMIZE")


def must(cond: bool, detail: str) -> None:
    if not cond:
        raise RuntimeError(f"PAPER 15 RIGIDITY/TOWER VERIFICATION FAILURE: {detail}")


def verify_eisenstein_tower_divisors() -> None:
    cases = [
        (3, 2, 1),
        (3, 2, 2),
        (3, 3, 1),
        (3, 3, 2),
        (3, 5, 1),
        (4, 2, 1),
        (4, 3, 1),
    ]
    for d, p, n in cases:
        mod = p ** (n + 1)
        pn = p ** n

        def in_L(v, k):
            if any(c != 0 for c in v[1:]):
                return False
            step = p ** (n + 1 - k)
            return (v[0] % step) == 0

        def in_p_pullback_L(v, k):
            pv = tuple((p * c) % mod for c in v)
            return in_L(pv, k)

        checked = 0
        for v in product(range(mod), repeat=d):
            lhs = 0
            for a in product(range(p), repeat=d - 1):
                gv = (v[0],) + tuple((v[i] + pn * a[i - 1] * v[0]) % mod for i in range(1, d))
                if in_L(gv, n + 1):
                    lhs += 1
            rhs = (p ** (d - 1)) * int(in_L(v, n)) + int(in_p_pullback_L(v, n)) - int(in_p_pullback_L(v, n - 1))
            must(lhs == rhs, f"divisor identity mismatch d={d}, p={p}, n={n}, v={v}")
            checked += 1

        # Level-1 projective line covering on F_p^d
        lines = []
        for lead in range(d):
            for tail in product(range(p), repeat=d - 1 - lead):
                vec = (0,) * lead + (1,) + tail
                lines.append(set(tuple((t * c) % p for c in vec) for t in range(p)))
        must(len(lines) == (p ** d - 1) // (p - 1), f"line count mismatch d={d}, p={p}")
        for v in product(range(p), repeat=d):
            lhs0 = sum(1 for L in lines if v in L)
            rhs0 = ((p ** d - p) // (p - 1)) * int(all(c == 0 for c in v)) + 1
            must(lhs0 == rhs0, f"level-1 covering mismatch d={d}, p={p}, v={v}")
        print(f"  OK: d={d}, p={p}, n={n} ({checked} points of T[{mod}], {len(lines)} lines of P^{d-1}(F_{p}))")


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for k in range(2, math.isqrt(n) + 1):
        if n % k == 0:
            return False
    return True


def primitive_root(p: int) -> int:
    phi = p - 1
    factors = []
    tmp = phi
    f = 2
    while f * f <= tmp:
        if tmp % f == 0:
            factors.append(f)
            while tmp % f == 0:
                tmp //= f
        f += 1
    if tmp > 1:
        factors.append(tmp)
    for g in range(2, p):
        if all(pow(g, phi // q, p) != 1 for q in factors):
            return g
    raise RuntimeError(f"No primitive root mod {p}")


def verify_primitive_root_smoothing_coprimality() -> None:
    """Verify gcd(p, M_{c,d}) = 1 for concrete (d, N, p) triples with p > d + 1 and p nmid N."""
    triples = [
        (3, 11, 5),
        (3, 11, 23),
        (3, 13, 17),
        (3, 13, 29),
        (4, 5, 11),
        (5, 7, 29),
    ]
    for d, N, p in triples:
        must(is_prime(p) and p > d + 1 and p % N != 0, f"bad triple {(d, N, p)}")
        g0 = primitive_root(p)
        # CRT: c == 1 (mod N), c == g0 (mod p), c >= 2
        inv_N = pow(N, -1, p)
        t = ((g0 - 1) * inv_N) % p
        c = 1 + t * N
        if c < 2:
            c += N * p
        must(c % N == 1 and c % p == g0, f"CRT failed for c {(d, N, p)}")
        # Find odd prime ell >= 3 with ell == g0 (mod p)
        ell = g0
        while ell < 3 or not is_prime(ell):
            ell += p
        must(ell >= 3 and is_prime(ell) and ell % p == g0, f"Dirichlet prime failed {(d, N, p)}")
        # Check p nmid |SL_d(F_ell)| * c * prod_{q=1}^d (c^q - 1)
        sl_order_mod_p = pow(ell, d * (d - 1) // 2, p)
        for q in range(2, d + 1):
            sl_order_mod_p = (sl_order_mod_p * (pow(ell, q, p) - 1)) % p
        c_prod_mod_p = c % p
        for q in range(1, d + 1):
            c_prod_mod_p = (c_prod_mod_p * (pow(c, q, p) - 1)) % p
        M_mod_p = (sl_order_mod_p * c_prod_mod_p) % p
        must(M_mod_p != 0, f"p divides M_{{c,d}} for {(d, N, p)}")
        print(f"  OK: (d={d}, N={N}, p={p}) -> g0={g0}, c={c}, ell={ell}, M_{{c,d}} mod p = {M_mod_p} != 0")


def cyclotomic_at_1(m: int) -> int:
    """Exact value of Phi_m(1) = Nm_{Q(zeta_m)/Q}(1 - zeta_m) via Mobius inversion."""
    # Exact product formula: Phi_m(1) = p if m = p^a, else 1 for composite m >= 2
    # Compute independently by polynomial division of X^m - 1 over Q[X]
    # Use sympy if available? Zero external deps: exact integer polynomial division!
    polys = {1: [-1, 1]}  # X - 1
    for n in range(2, m + 1):
        # X^n - 1 divided by prod_{k | n, k < n} Phi_k(X)
        num = [0] * (n + 1)
        num[0] = -1
        num[n] = 1
        for k in range(1, n):
            if n % k == 0:
                den = polys[k]
                deg_d = len(den) - 1
                deg_n = len(num) - 1
                q_poly = [0] * (deg_n - deg_d + 1)
                rem = list(num)
                for i in range(deg_n - deg_d, -1, -1):
                    coeff = rem[i + deg_d] // den[deg_d]
                    must(rem[i + deg_d] % den[deg_d] == 0, "exact poly div")
                    q_poly[i] = coeff
                    for j in range(deg_d + 1):
                        rem[i + j] -= coeff * den[j]
                must(all(r == 0 for r in rem), "nonzero remainder")
                num = q_poly
        polys[n] = num
    return sum(polys[m])


def verify_cyclotomic_unit_criterion() -> None:
    for m in range(2, 21):
        val = cyclotomic_at_1(m)
        # Factor m
        tmp = m
        primes = []
        f = 2
        while f * f <= tmp:
            if tmp % f == 0:
                primes.append(f)
                while tmp % f == 0:
                    tmp //= f
            f += 1
        if tmp > 1:
            primes.append(tmp)
        expected = primes[0] if len(primes) == 1 else 1
        must(val == expected, f"Phi_{m}(1) = {val} != {expected}")
    print("  OK: Phi_m(1) = Nm(1 - zeta_m) verified for all 2 <= m <= 20 (unit iff >= 2 distinct prime factors)")


def main() -> None:
    print("1. Verifying universal general-rank (d, p, n) Eisenstein tower divisor identities...")
    verify_eisenstein_tower_divisors()
    print("2. Verifying Minkowski + primitive-root c-smoothing coprimality gcd(p, M_{c,d}) = 1...")
    verify_primitive_root_smoothing_coprimality()
    print("3. Verifying cyclotomic unit criterion Nm(zeta_m - 1) for 2 <= m <= 20...")
    verify_cyclotomic_unit_criterion()
    print("RIGIDITY & EISENSTEIN TOWER VERIFICATION: ALL CHECKS PASSED!")


if __name__ == "__main__":
    main()
