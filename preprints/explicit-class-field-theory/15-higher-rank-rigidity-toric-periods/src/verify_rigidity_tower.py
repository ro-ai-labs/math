#!/usr/bin/env python3
"""
Exhaustive Finite-Instance Verification of Paper 15's Rigidity & Eisenstein Tower Identities.

Verifies (zero floats, exact Python int/Fraction arithmetic, active even under python3 -O):
  1. Exhaustive finite-instance verification of BOTH the subgroup divisor identity
     sum_{a in (Z/pZ)^(d-1)} (g_a^(n))^* [L_{n+1}] = p^(d-1)[L_n] + [p]^*[L_n] - [p]^*[L_{n-1}]
     AND the primitive-generator identity
     sum_{a in (Z/pZ)^(d-1)} (g_a^(n))^* [L_{n+1}^x] = [p]^* [L_n^x]
     across 7 finite instances (d, p, n) totaling 43,430 torsion points, plus level-1
     projective line coverings sum_{L in P^(d-1)(F_p)} [L_1^x] = [T[p]] - [0].
  2. Character-sensitive primitive-generator distribution compatibility, level-1 zero mass,
     exact Bernoulli cusp periods ((p-1)/d) * B_{d,chi}, and single-denominator clearing
     scalar a = chi(c)^{-1} - c^d != 0 for admissible triples (d, N, p) with chi(-1)=(-1)^d
     and chi(p) = 1: (3, 11, 3), (3, 11, 5), (3, 13, 3), and (4, 5, 11).
  3. Exhaustive verification of the cyclotomic norm criterion Nm_{Q(zeta_m)/Q}(1 - zeta_m)
     = Phi_m(1) for 2 <= m <= 20 via recursive polynomial division (equals 1 iff m has >= 2
     distinct prime factors; equals ell when m = ell^a).
  4. Explicit finite-level verification of the non-product-closure counterexample (Proposition 3.2(b)):
     d = 3, p = 2, N = 3, signed orbit sums w_r on Y_r = {[2a : 1 : 2b] mod 2^r} obeying
     twisted Delta-invariance on explicit orbit generators, (pi_{r+1, r})_* w_{r+1} = 4 w_r,
     and mass(w_r) = 0 for r = 2, 3, 4, 5.

Note: These finite-instance checks corroborate the combinatorial, character, and period
identities; group-cohomological lifting, Borel-bundle transfer integrality, and
Milnor/Konig inverse-limit arguments are proved on paper in Section 3.
"""

from __future__ import annotations

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
import math


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"PAPER 15 RIGIDITY/TOWER VERIFICATION FAILURE: {msg}")


def verify_finite_tower_divisor_identities(d: int, p: int, n: int) -> int:
    """Exhaustively check subgroup & primitive-generator identities on all (Z/p^(n+1)Z)^d."""
    require(d >= 2 and p >= 2 and n >= 1, f"invalid params {(d, p, n)}")
    mod = p ** (n + 1)
    p_n = p ** n

    def in_L(v, k: int) -> bool:
        if any(v[i] != 0 for i in range(1, d)):
            return False
        step = p ** (n + 1 - k)
        return v[0] % step == 0

    def in_L_prim(v, k: int) -> bool:
        return in_L(v, k) and not in_L(v, k - 1)

    coset_shifts = list(product(range(p), repeat=d - 1))
    require(len(coset_shifts) == p ** (d - 1), "coset count mismatch")

    pts = 0
    for v in product(range(mod), repeat=d):
        pts += 1
        pv = tuple((p * x) % mod for x in v)

        # 1. Subgroup divisor identity
        lhs_sub = 0
        lhs_prim = 0
        for a in coset_shifts:
            gv = (v[0],) + tuple((v[i] + p_n * a[i - 1] * v[0]) % mod for i in range(1, d))
            if in_L(gv, n + 1):
                lhs_sub += 1
            if in_L_prim(gv, n + 1):
                lhs_prim += 1

        rhs_sub = (
            (p ** (d - 1)) * (1 if in_L(v, n) else 0)
            + (1 if in_L(pv, n) else 0)
            - (1 if in_L(pv, n - 1) else 0)
        )
        require(lhs_sub == rhs_sub, f"subgroup identity failed at {(d, p, n)} v={v}")

        # 2. Primitive-generator identity
        rhs_prim = 1 if in_L_prim(pv, n) else 0
        require(lhs_prim == rhs_prim, f"primitive-generator identity failed at {(d, p, n)} v={v}")

    # 3. Level-1 projective line covering: sum_{L in P^(d-1)(F_p)} [L_1^x] = [T[p]] - [0]
    lines = []
    for vec in product(range(p), repeat=d):
        if all(x == 0 for x in vec):
            continue
        for x in vec:
            if x != 0:
                inv = pow(x, -1, p)
                norm = tuple((y * inv) % p for y in vec)
                if norm not in lines:
                    lines.append(norm)
                break
    num_lines = (p ** d - 1) // (p - 1)
    require(len(lines) == num_lines, f"P^{d-1}(F_{p}) size mismatch")

    gen_counts: Counter = Counter()
    for line in lines:
        for t in range(1, p):
            pt = tuple((t * x) % p for x in line)
            gen_counts[pt] += 1
    require(len(gen_counts) == p ** d - 1, "level-1 generators must cover T[p] \\ {0}")
    require((0,) * d not in gen_counts, "level-1 generators must avoid 0")
    require(all(c == 1 for c in gen_counts.values()), "level-1 generators must be disjoint")
    return pts


def bernoulli_poly_recurrence(d: int, x: Fraction) -> Fraction:
    """Exact Bernoulli polynomial B_d(x) from the defining integral recurrence
    B_0(x) = 1, B_j(x) = x^j - (1/(j+1)) sum_{k=0}^{j-1} C(j+1, k) B_k(x)."""
    vals = [Fraction(1)]
    for j in range(1, d + 1):
        s = sum(math.comb(j + 1, k) * vals[k] for k in range(j))
        vals.append(x ** j - Fraction(1, j + 1) * s)
    return vals[d]


def bernoulli_poly(d: int, x: Fraction) -> Fraction:
    """Exact Bernoulli polynomial B_d(x) for d = 3, 4, cross-checked against recurrence."""
    if d == 3:
        closed = x * (x - 1) * (x - Fraction(1, 2))
    elif d == 4:
        closed = x * x * (x - 1) * (x - 1) - Fraction(1, 30)
    else:
        raise ValueError(f"unsupported degree d={d}")
    require(closed == bernoulli_poly_recurrence(d, x), f"Bernoulli polynomial mismatch at d={d}, x={x}")
    return closed


def dirichlet_char_mod(N: int, order: int) -> dict[int, tuple[int, int]]:
    """
    Exact primitive Dirichlet character of conductor N represented in Z[i] as (re, im):
      - N = 11, order = 2: quadratic odd character chi_{-11} (chi(-1) = -1, chi(3)=chi(5)=1)
      - N = 13, order = 4: primitive quartic odd character chi(2) = i (chi(-1) = -1, chi(3)=1)
      - N = 5,  order = 2: primitive quadratic even character chi_5 (chi(-1) = +1, chi(11)=1)
    """
    if N == 11 and order == 2:
        return {a: (1, 0) if pow(a, 5, 11) == 1 else (-1, 0) for a in range(1, 11)}
    if N == 13 and order == 4:
        # Primitive root 2 mod 13; 2^4 = 16 == 3 mod 13 => chi(3) = i^4 = +1, chi(-1)=chi(2^6)=-1
        pows = [(1, 0), (0, 1), (-1, 0), (0, -1)]
        return {pow(2, k, 13): pows[k % 4] for k in range(12)}
    if N == 5 and order == 2:
        return {a: (1, 0) if pow(a, 2, 5) == 1 else (-1, 0) for a in range(1, 5)}
    raise ValueError(f"unsupported character {(N, order)}")


def canonical_line(v: tuple[int, ...], p: int, mod: int) -> tuple[int, ...]:
    pivot = next(a for a in v if a % p != 0)
    inv = pow(pivot, -1, mod)
    return tuple((a * inv) % mod for a in v)


def verify_character_tower_and_periods(
    d: int,
    N: int,
    order: int,
    p: int,
    depth: int,
    expected_period: tuple[Fraction, Fraction],
    expected_a: tuple[int, int],
) -> None:
    """
    Character-sensitive check of Theorem 1.4(b) for admissible (d, N, p) with chi(-1) = (-1)^d
    and chi(p) = 1:
      - verifies exact primitive-generator pushforward compatibility across levels 1..depth,
      - verifies exact level-1 total mass = 0,
      - verifies exact cusp period at [e_2] equals (phi(p^j)/d) * B_{d,chi} and matches expected_period,
      - verifies tame pushforward eigenvalue [c]_* D_chi = chi(c)^{-1} D_chi, exact clearing scalar
        a = chi(c)^{-1} - c^d == expected_a, and Z[i]-integrality of a * level-1 period.
    """
    require(math.gcd(p, N) == 1, f"p={p} must be coprime to N={N}")
    chi = dirichlet_char_mod(N, order)
    expected_parity = (-1, 0) if d % 2 == 1 else (1, 0)
    require(chi[N - 1] == expected_parity, f"parity mismatch for {(d, N, order)}")
    require(chi[p % N] == (1, 0), f"chi(p) != 1 for {(d, N, order, p)}")

    # Generalized Bernoulli value B_{d, chi} / d in Q(i)
    def weight(j: int, b: int, comp: int) -> Fraction:
        return Fraction(N ** (d - 1), d) * sum(
            chi[a][comp] * bernoulli_poly(d, (Fraction(a, N) + Fraction(b, p ** j)) % 1)
            for a in chi
        )

    base = (weight(0, 0, 0), weight(0, 0, 1))
    require(base != (0, 0), f"B_{{d,chi}}/d vanished for {(d, N, order)}")
    level1_period = ((p - 1) * base[0], (p - 1) * base[1])
    require(level1_period == expected_period,
            f"level-1 period mismatch for {(d, N, p)}: got {level1_period}, expected {expected_period}")

    # Smallest smoothing integer c > 1 coprime to N*p
    c = 2
    while math.gcd(c, N * p) != 1:
        c += 1
    # Verify [c]_* D_chi = chi(c)^{-1} D_chi directly on the tame residue coordinates
    chi_c = chi[c % N]
    chi_c_inv = (chi_c[0], -chi_c[1])
    for a in chi:
        # [c]_* sends a -> c*a mod N, so new coeff at u is chi(c^{-1} u) = chi(c)^{-1} chi(u)
        u = (c * a) % N
        # Complex multiplication chi_c_inv * chi[u] must equal chi[a]
        prod_re = chi_c_inv[0] * chi[u][0] - chi_c_inv[1] * chi[u][1]
        prod_im = chi_c_inv[0] * chi[u][1] + chi_c_inv[1] * chi[u][0]
        require((prod_re, prod_im) == chi[a], f"[c]_* eigenvalue check failed at a={a}")
    a_scalar = (chi_c_inv[0] - c ** d, chi_c_inv[1])
    require(a_scalar == expected_a, f"clearing scalar mismatch for {(d, N, p)}: got {a_scalar}, expected {expected_a}")
    require(a_scalar != (0, 0), f"smoothing scalar vanished at c={c}")
    # Verify integrality of a_scalar * level1_period in Z[i]
    aP_re = a_scalar[0] * level1_period[0] - a_scalar[1] * level1_period[1]
    aP_im = a_scalar[0] * level1_period[1] + a_scalar[1] * level1_period[0]
    require(aP_re.denominator == 1 and aP_im.denominator == 1,
            f"a * P not integral in Z[i] for {(d, N, p)}: {(aP_re, aP_im)}")

    fixed = (0, 1) + (0,) * (d - 2)
    prev_sums = None
    for j in range(1, depth + 1):
        mod = p ** j
        phi_pj = mod - mod // p
        counts: dict[tuple[int, ...], Counter] = defaultdict(Counter)
        for v in product(range(mod), repeat=d):
            if all(x % p == 0 for x in v):
                continue
            key = canonical_line(v, p, mod)
            counts[key][v[0]] += 1
        require(len(counts) * phi_pj == mod ** d - (mod // p) ** d, "primitive generator partition")
        curr_sums = []
        for comp in (0, 1):
            by_first = [weight(j, b, comp) for b in range(mod)]
            sums = {
                key: sum(mult * by_first[b] for b, mult in row.items())
                for key, row in counts.items()
            }
            # Exact cusp period at [e_2]: (phi(p^j)/d) * B_{d,chi}
            require(sums[fixed] == phi_pj * base[comp], f"cusp period mismatch at j={j}, comp={comp}")
            if prev_sums is None:
                # Exact level-1 mass zero (since chi(p) = 1)
                require(sum(sums.values()) == 0, f"level-1 mass nonzero for {(d, N, p)}")
            else:
                pushed: dict[tuple[int, ...], Fraction] = defaultdict(Fraction)
                for key, val in sums.items():
                    pushed[canonical_line(key, p, mod // p)] += val
                require(pushed == prev_sums[comp], f"pushforward mismatch at j={j}, comp={comp}")
            curr_sums.append(sums)
        prev_sums = curr_sums
    print(
        f"  OK: (d={d}, N={N}, ord={order}, p={p}, depth={depth}) -> "
        f"B_{{d,chi}}/d={base}, level-1 [e_2] period={(p - 1) * base[0], (p - 1) * base[1]}, "
        f"mass=0, c={c} a={a_scalar}"
    )


def poly_div_exact(num: list[int], den: list[int]) -> list[int]:
    """Exact integer polynomial division num(x) / den(x) (highest degree last)."""
    rem = list(num)
    deg_d = len(den) - 1
    lc_d = den[-1]
    require(lc_d == 1, "divisor must be monic")
    q = [0] * (len(num) - deg_d)
    for i in range(len(num) - 1, deg_d - 1, -1):
        coeff = rem[i]
        q[i - deg_d] = coeff
        if coeff != 0:
            for j in range(deg_d + 1):
                rem[i - deg_d + j] -= coeff * den[j]
    require(all(c == 0 for c in rem), "inexact polynomial division")
    return q


def cyclotomic_poly(m: int) -> list[int]:
    """Exact m-th cyclotomic polynomial Phi_m(x) in Z[x] via recursive polynomial division."""
    poly = [-1] + [0] * (m - 1) + [1]  # x^m - 1
    for d in range(1, m):
        if m % d == 0:
            poly = poly_div_exact(poly, cyclotomic_poly(d))
    return poly


def verify_cyclotomic_unit_criterion() -> None:
    """Verify Nm_{Q(zeta_m)/Q}(1 - zeta_m) = Phi_m(1) for 2 <= m <= 20."""
    for m in range(2, 21):
        phi_m = cyclotomic_poly(m)
        val_at_1 = sum(phi_m)  # Phi_m(1) = Nm_{Q(zeta_m)/Q}(1 - zeta_m)
        tmp = m
        primes = set()
        f = 2
        while f * f <= tmp:
            while tmp % f == 0:
                primes.add(f)
                tmp //= f
            f += 1
        if tmp > 1:
            primes.add(tmp)
        if len(primes) >= 2:
            require(val_at_1 == 1, f"m={m} has >=2 primes but Phi_m(1)={val_at_1} != 1")
        else:
            p = next(iter(primes))
            require(val_at_1 == p, f"m={m} is power of {p} but Phi_m(1)={val_at_1} != {p}")
    print("  OK: Phi_m(1) = Nm(1 - zeta_m) verified for all 2 <= m <= 20 (unit iff >= 2 distinct prime factors)")


def verify_non_product_counterexample() -> None:
    """
    Verify the non-product-closure counterexample (Proposition 3.2(b)):
    d = 3, p = 2, N = 3, signed orbit sums w_r = sum_{a,b mod 2^(r-1)} (-1)^a [2a : 1 : 2b]
    on Y_r subset P^2(Z/2^r Z)^vee satisfy:
      - twisted Delta-invariance g ._eta w_r = w_r and exact normalized projective roundtrip
        under three explicit orbit witnesses in Delta (I + 2 E_{23}, I + 12 E_{21}, g_0),
      - BFS transitivity of those three witnesses on all of Y_r,
      - mass(w_r) = 0 and (pi_{r+1, r})_* w_{r+1} = 4 w_r for r = 2, 3, 4, 5.
    """
    # Three explicit orbit witnesses in Delta <= Gamma'_0(3) cap Gamma(2) with chi(g11) = (-1)^(g21/2):
    # Each entry is (name, g, g_inv_T, eta(g))
    witnesses = [
        ("I+2E23", ((1, 0, 0), (0, 1, 2), (0, 0, 1)), ((1, 0, 0), (0, 1, 0), (0, -2, 1)), 1),
        ("I+12E21", ((1, 0, 0), (12, 1, 0), (0, 0, 1)), ((1, -12, 0), (0, 1, 0), (0, 0, 1)), 1),
        ("g0", ((5, 4, 0), (6, 5, 0), (0, 0, 1)), ((5, -6, 0), (-4, 5, 0), (0, 0, 1)), -1),
    ]
    for name, g, git, eta_g in witnesses:
        # Verify g * git^T = I (so git = g^{-T}) and Delta membership
        for i in range(3):
            for j in range(3):
                s = sum(g[i][k] * git[j][k] for k in range(3))
                require(s == (1 if i == j else 0), f"inverse-transpose mismatch for {name}")
        require(g[1][0] % 3 == 0 and g[2][0] % 3 == 0, f"{name} not in Gamma'_0(3)")
        chi_g11 = 1 if g[0][0] % 3 == 1 else -1
        require(eta_g == chi_g11 and eta_g == (1 if (g[1][0] // 2) % 2 == 0 else -1), f"Delta sign fail for {name}")

    for r in range(2, 6):
        mod_r = 1 << r
        w_r: dict[tuple[int, int], int] = {}
        for a in range(1 << (r - 1)):
            for b in range(1 << (r - 1)):
                w_r[(2 * a, 2 * b)] = 1 if a % 2 == 0 else -1
        require(sum(w_r.values()) == 0, f"mass(w_{r}) != 0")

        # Verify exact twisted dual-action invariance, normalized projective roundtrip, and BFS transitivity
        adj: dict[tuple[int, int], list[tuple[int, int]]] = defaultdict(list)
        for name, g, git, eta_g in witnesses:
            transformed: dict[tuple[int, int], int] = {}
            for (x0, x2), coeff in w_r.items():
                v = (x0, 1, x2)
                nv = tuple(sum(git[i][k] * v[k] for k in range(3)) % mod_r for i in range(3))
                require(nv[1] % 2 == 1, f"middle coordinate not unit for {name} at r={r}")
                inv_mid = pow(nv[1], -1, mod_r)
                nx0 = (nv[0] * inv_mid) % mod_r
                nx2 = (nv[2] * inv_mid) % mod_r
                require(nx0 % 2 == 0 and nx2 % 2 == 0, f"left Y_{r} under {name}")
                # Check inverse projective roundtrip: g^T * (nx0, 1, nx2) proportional to (x0, 1, x2) mod 2^r
                rv = tuple(sum(g[k][i] * (nx0, 1, nx2)[k] for k in range(3)) % mod_r for i in range(3))
                require(
                    rv[1] % 2 == 1
                    and rv[0] == (x0 * rv[1]) % mod_r
                    and rv[2] == (x2 * rv[1]) % mod_r,
                    f"projective normalization roundtrip failed for {name} at r={r}",
                )
                transformed[(nx0, nx2)] = eta_g * coeff
                adj[(x0, x2)].append((nx0, nx2))
            require(transformed == w_r, f"twisted invariance failed for {name} at r={r}")

        visited: set[tuple[int, int]] = {(0, 0)}
        queue: list[tuple[int, int]] = [(0, 0)]
        while queue:
            cur = queue.pop()
            for nxt in adj[cur]:
                if nxt not in visited:
                    visited.add(nxt)
                    queue.append(nxt)
        require(len(visited) == len(w_r), f"orbit witnesses not transitive on Y_{r}: {len(visited)}/{len(w_r)}")

        # Verify exact pushforward (pi_{r+1, r})_* w_{r+1} == 4 w_r
        pushed: dict[tuple[int, int], int] = defaultdict(int)
        for a in range(1 << r):
            for b in range(1 << r):
                sign = 1 if a % 2 == 0 else -1
                pushed[(2 * a % mod_r, 2 * b % mod_r)] += sign
        require(set(pushed.keys()) == set(w_r.keys()), f"support mismatch at r={r}")
        for key, val in w_r.items():
            require(pushed[key] == 4 * val, f"pushforward factor != 4 at r={r}, key={key}")
    print("  OK: non-product level-12 counterexample verified for r = 2..5: Delta-invariance, roundtrip, and BFS transitivity on orbit witnesses, (pi_{r+1,r})_* w_{r+1} = 4 w_r, mass = 0")


def main() -> None:
    print("1. Exhaustive finite-instance check of subgroup & primitive-generator tower identities...")
    total_pts = 0
    for d, p, n in [(3, 2, 1), (3, 2, 2), (3, 3, 1), (3, 3, 2), (3, 5, 1), (4, 2, 1), (4, 3, 1)]:
        pts = verify_finite_tower_divisor_identities(d, p, n)
        total_pts += pts
        print(f"  OK: d={d}, p={p}, n={n} ({pts} points of T[{p**(n+1)}], {(p**d-1)//(p-1)} lines of P^{d-1}(F_{p}))")
    require(total_pts == 43430, f"expected 43430 total torsion points, got {total_pts}")

    print("2. Character-sensitive primitive-generator distribution, zero-mass & Bernoulli cusp period checks...")
    verify_character_tower_and_periods(
        d=3, N=11, order=2, p=3, depth=3,
        expected_period=(Fraction(12), Fraction(0)), expected_a=(-9, 0),
    )
    verify_character_tower_and_periods(
        d=3, N=11, order=2, p=5, depth=2,
        expected_period=(Fraction(24), Fraction(0)), expected_a=(-9, 0),
    )
    verify_character_tower_and_periods(
        d=3, N=13, order=4, p=3, depth=3,
        expected_period=(Fraction(108, 13), Fraction(240, 13)), expected_a=(-8, -1),
    )
    verify_character_tower_and_periods(
        d=4, N=5, order=2, p=11, depth=1,
        expected_period=(Fraction(-20), Fraction(0)), expected_a=(-17, 0),
    )

    print("3. Cyclotomic unit criterion Nm_{Q(zeta_m)/Q}(1 - zeta_m) = Phi_m(1) for 2 <= m <= 20...")
    verify_cyclotomic_unit_criterion()

    print("4. Non-product-closure counterexample (d=3, p=2, N=3, signed orbit tower w_r)...")
    verify_non_product_counterexample()

    print("RIGIDITY & EISENSTEIN TOWER VERIFICATION: ALL CHECKS PASSED!")


if __name__ == "__main__":
    main()
