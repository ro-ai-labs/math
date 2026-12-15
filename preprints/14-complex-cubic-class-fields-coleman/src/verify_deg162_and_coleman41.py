"""Independent exact algebraic & 3-adic verification of the conductor-81 (degree-162) layer
A_3 over D = -31, q = (11, theta - 9), plus exact 41-term Coleman interpolation and
the two-prime group-ring smoothing removal identity.

Verifies from scratch (zero external cached outputs):
  1. Decompression of (T_27, b_27) and SHA-256 digest match.
  2. Exact Pell anti-unit identity T_27^2 + (2 + theta) * b_27^2 == 4 in E_3 (degree 81).
  3. Exact relative norms:
       V_3 * sigma^9(V_3) * sigma^{18}(V_3) == V_2,
       N_{H_3/H_2}(A_3) == A_2,
       The lower norms are checked in verify_supplement.py.
  4. Unconditional degree-162 certificate mod prime 9397: all 162 conjugates of A_3 are
     distinct mod 9397 => [Q(A_3) : Q] == 162 => Q(A_3) == H_3.
  5. Exact distinguished-polynomial Coleman interpolation over Z_3[i][lambda]:
       - A_0, A_1, A_2 force 14 coefficients mod 3;
       - A_0, A_1, A_2, A_3 force 41 coefficients mod 3 (matching all 14 forced terms!),
         14 terms mod 9, 5 terms mod 27, 2 terms mod 81;
       - This interpolates the unit series. The integral logarithm uses a separate theorem.
  6. Exact two-prime group-ring identity a(X)*(-13 - X) + b(X)*(X^21 - 17) == 2 mod (X^27 - 1).
"""
import json
import time
from hashlib import sha256
from flint import fmpz, fmpq, fmpz_poly, fmpq_poly


ROWS_27 = """
-1898304 399650 -1525596 -2557718 4278754 -1002694
481802 2929158 -2010264 87138 1247718 -1860358
-1140528 111285 -460384 -342770 1660163 -484689
-442462 1087226 -302897 167931 369739 -792019
1266206 -1339743 2550308 1896740 -1828091 -663163
-780934 -3062568 2552925 267753 -1224767 1391917
1174969 -230611 2322142 923897 -1747064 732825
741813 -977292 -2275205 597038 -611840 380585
599459 939217 -2941176 -1445717 2263722 -42171
1011001 2244315 -2138951 -288352 499871 186070
-553664 -87007 -1754852 -1596174 1543925 957913
1006677 -22096 2048062 -730807 -21493 193470
-101443 -1591685 1162948 359821 -1530430 778929
-1517277 -843407 2642763 1366040 -2623163 409706
-424313 629727 2061156 1603387 -2369820 -767731
-973933 -515446 -1985467 -382500 412030 -56965
1432919 1204390 -1655879 -1127348 1122152 -757287
823396 -563058 -1366282 -2147774 2672554 -84388
279041 814235 -2380480 -681737 532190 324051
1694075 -12904 340721 -123774 -202732 -411865
-591175 -1379281 124500 1305583 -2022910 1382799
656143 251345 1312156 1395927 -3198302 1442493
1570438 -3592043 2140571 734625 -1764802 1164920
1919973 -2678956 -906707 -866818 1154990 706849
2558790 853864 -1967797 -667409 714575 -330437
816702 -1527568 -2099874 -1092124 2606270 71034
1488599 1235217 -2248997 -68770 212409 -540876
"""

T3_D31 = [20, -13, -22, -1, 0, 3, -7, 5, 7]
b3_D31 = [4, -19, 17, 0, 2, -3, -2, 7, -6]
T9_D31 = [
    6023262, -14723732, 8641315, 56964976, -139212523, 81670842,
    26463893, -64364364, 37488811, -165053734, 403414051, -236713251,
    -76120331, 185095330, -107771627, 117180047, -286254749, 167835804,
    55662884, -135472011, 78985635, -22291643, 54434573, -31897544,
    -10815176, 26338346, -15370817,
]
b9_D31 = [
    6718531, -6763113, -4518905, 64370016, -64813585, -43271375,
    36806194, -37194762, -24544407, -185360493, 186615352, 124637536,
    -106794806, 107936928, 71195197, 134937097, -135916298, -90636245,
    75381903, -76145380, -50316236, -26135687, 26334286, 17542045,
    -14279215, 14417845, 9539933,
]


def minpoly_w(m):
    if not isinstance(m, int) or m < 1:
        raise ValueError(f"m must be a power of 3, got {m!r}")
    rem = m
    while rem % 3 == 0:
        rem //= 3
    if rem != 1:
        raise ValueError(f"m must be a power of 3, got {m!r}")
    W = fmpz_poly([0, 1])
    if m == 1:
        return W + 1
    g = W
    k = 1
    while k < m:
        g = g**3 - 3 * g
        k *= 3
    return g + 1


def decompress_T27_b27():
    W = fmpz_poly([0, 1])
    g = minpoly_w(27)
    C = [fmpz_poly([2]), W]
    for _ in range(2, 81):
        C.append((W * C[-1] - C[-2]) % g)
    E = [
        -27, -23, 0, -25, -16, -1, -21, -15, 10,
        -17, -18, 2, -23, -21, 9, -24, -17, 0,
        -27, -18, 5, -24, -19, 2, -25, -26,
    ]
    inv = fmpz_poly([1])
    g_tail = fmpz_poly(g.coeffs()[1:])
    for k, h in enumerate(E):
        z = C[pow(2, k - 1, 81)]
        if h > 0:
            z = (-g_tail(z)) % g
        inv = (inv * (z ** abs(h))) % g
    D = [list(map(int, line.split())) for line in ROWS_27.strip().splitlines()]
    C[0] = fmpz_poly([1])
    V = [sum((a * c for a, c in zip(col, C)), fmpz_poly([])) * inv % g for col in zip(*D)]
    T27 = [int(v[k]) for k in range(27) for v in V[:3]]
    b27 = [int(v[k]) for k in range(27) for v in V[3:]]
    return T27, b27, g


def vec_to_triples(vec, m):
    """Return 3 fmpz_polys [p0(w), p1(w), p2(w)] representing p0(w) + p1(w)*theta + p2(w)*theta^2."""
    return [fmpz_poly([vec[3 * j + t] for j in range(m)]) for t in range(3)]


def e_add(A, B):
    return [a + b for a, b in zip(A, B)]


def e_sub(A, B):
    return [a - b for a, b in zip(A, B)]


def e_mul(A, B, g):
    """Exact multiplication in Z[theta, w] / (theta^3 + theta - 1, g(w))."""
    p0 = (A[0] * B[0]) % g
    p1 = (A[0] * B[1] + A[1] * B[0]) % g
    p2 = (A[0] * B[2] + A[1] * B[1] + A[2] * B[0]) % g
    p3 = (A[1] * B[2] + A[2] * B[1]) % g
    p4 = (A[2] * B[2]) % g
    # theta^3 = 1 - theta, theta^4 = theta - theta^2
    return [(p0 + p3) % g, (p1 - p3 + p4) % g, (p2 - p4) % g]


def e_scale_int(k, A):
    return [k * a for a in A]


def e_compose(A, sub_w, g):
    """Evaluate A(theta, sub_w) mod g(w)."""
    # Precompute powers of sub_w mod g
    d = max(a.degree() for a in A)
    pows = [fmpz_poly([1])]
    for _ in range(max(0, d)):
        pows.append((pows[-1] * sub_w) % g)
    out = []
    for a in A:
        acc = fmpz_poly([])
        for k in range(a.degree() + 1):
            ck = int(a[k])
            if ck:
                acc += ck * pows[k]
        out.append(acc % g)
    return out


def h_mul(P, Q, g):
    """Multiply in H = E[d]/(d^2 + 2 + theta), represented as (re_E, im_E)."""
    D = [fmpz_poly([-2]), fmpz_poly([-1]), fmpz_poly([0])]
    re = e_add(e_mul(P[0], Q[0], g), e_mul(D, e_mul(P[1], Q[1], g), g))
    im = e_add(e_mul(P[0], Q[1], g), e_mul(P[1], Q[0], g))
    return (re, im)


def verify_two_prime_bezout():
    """Verify exact group-ring identity a(X)*(-13 - X) + b(X)*(X^21 - 17) == 2 mod (X^27 - 1)."""
    a = [
        6, 3, 8, -6, 4, 4, -6, 8, -7,
        3, 6, -7, 8, 5, -3, 3, 5, 0,
        7, -7, 1, -3, 0, -7, -7, -1, -8,
    ]
    b = [
        -4, -3, -6, 4, -3, -3, 4, -6, 5,
        -2, -5, 5, -6, -4, 2, -2, -4, 0,
        -5, 5, 0, 2, 0, 5, 6, 1, 6,
    ]
    pa = fmpz_poly(a)
    pb = fmpz_poly(b)
    D13 = fmpz_poly([-13, -1])
    D17 = fmpz_poly([-17] + [0] * 20 + [1])
    mod_p = fmpz_poly([-1] + [0] * 26 + [1])
    rem = (pa * D13 + pb * D17) % mod_p
    assert rem == fmpz_poly([2]), f"Bezout identity failed: {rem}"
    print("1. Two-prime group-ring Bezout identity a(X)*(-13-X) + b(X)*(X^21-17) == 2 mod (X^27-1): EXACT PASS!")


def verify_deg162_mod_9397(T27, b27):
    """Unconditional degree-162 certificate: 162 distinct residues of A_3 modulo 9397 => Q(A_3) = H_3."""
    p = 9397
    assert fmpz(p).is_prime()
    thetas = [1596, 2898, 4903]
    ds_pairs = [(1267, 8130), (4177, 5220), (2297, 7100)]
    for th, (d1, d2) in zip(thetas, ds_pairs):
        assert (th**3 + th - 1) % p == 0
        assert (d1 * d1 + th + 2) % p == 0 and (d2 * d2 + th + 2) % p == 0
        assert (d1 + d2) % p == 0 and d1 != d2
    zeta = 100
    assert pow(zeta, 81, p) == 1 and pow(zeta, 27, p) != 1
    ws = [(pow(zeta, pow(2, j, 81), p) + pow(zeta, (-pow(2, j, 81)) % 81, p)) % p for j in range(27)]
    assert len(set(ws)) == 27
    inv2 = pow(2, -1, p)
    residues = set()
    for th, dpair in zip(thetas, ds_pairs):
        th2 = (th * th) % p
        for w in ws:
            # Evaluate T27(th, w) and b27(th, w) mod p
            Tv, bv, wp = 0, 0, 1
            for j in range(27):
                t_c = (T27[3 * j] + T27[3 * j + 1] * th + T27[3 * j + 2] * th2) % p
                b_c = (b27[3 * j] + b27[3 * j + 1] * th + b27[3 * j + 2] * th2) % p
                Tv = (Tv + t_c * wp) % p
                bv = (bv + b_c * wp) % p
                wp = (wp * w) % p
            for d in dpair:
                V = ((Tv + bv * d) * inv2) % p
                A = (V * V) % p
                residues.add(A)
    assert len(residues) == 162, f"Expected 162 distinct residues, got {len(residues)}"
    print(f"4. Unconditional degree-162 certificate mod {p}: {len(residues)}/162 DISTINCT residues => Q(A_3) = H_3 PROVED!")


def verify_coleman_41_interpolation(T27, b27):
    """Exact distinguished-polynomial Coleman interpolation over (Z/3^K)[i][lambda] from A_0, A_1, A_2, A_3!"""
    # Work in (Z/3^K)[i][lam] with guard precision K = 40!
    K_work = 40
    MOD = 3 ** K_work
    # Lift theta = -1 mod 3 (theta^3 + theta - 1 = 0) and k = 2 mod 3 (k^2 = 2 + theta, d = k*i)
    th = (-1) % MOD
    for _ in range(12):
        th = (th - (th**3 + th - 1) * pow(3 * th**2 + 1, -1, MOD)) % MOD
    assert (th**3 + th - 1) % MOD == 0
    kv = 2 % MOD
    for _ in range(12):
        kv = (kv - (kv**2 - (2 + th)) * pow(2 * kv, -1, MOD)) % MOD
    assert (kv**2 - (2 + th)) % MOD == 0

    # Polynomial arithmetic over (Z/MOD)[i][lam] represented as list of (re, im) pairs
    def qi_add(a, b):
        return ((a[0] + b[0]) % MOD, (a[1] + b[1]) % MOD)

    def qi_sub(a, b):
        return ((a[0] - b[0]) % MOD, (a[1] - b[1]) % MOD)

    def qi_mul(a, b):
        return ((a[0] * b[0] - a[1] * b[1]) % MOD, (a[0] * b[1] + a[1] * b[0]) % MOD)

    def qi_conj(a):
        return (a[0], (-a[1]) % MOD)

    def p_trim(P):
        while len(P) > 1 and P[-1] == (0, 0):
            P.pop()
        return P

    def p_add(A, B):
        n = max(len(A), len(B))
        out = [(0, 0)] * n
        for i in range(n):
            a = A[i] if i < len(A) else (0, 0)
            b = B[i] if i < len(B) else (0, 0)
            out[i] = qi_add(a, b)
        return p_trim(out)

    def p_sub(A, B):
        n = max(len(A), len(B))
        out = [(0, 0)] * n
        for i in range(n):
            a = A[i] if i < len(A) else (0, 0)
            b = B[i] if i < len(B) else (0, 0)
            out[i] = qi_sub(a, b)
        return p_trim(out)

    def p_mul(A, B):
        out = [(0, 0)] * (len(A) + len(B) - 1)
        for i, a in enumerate(A):
            if a != (0, 0):
                for j, b in enumerate(B):
                    if b != (0, 0):
                        out[i + j] = qi_add(out[i + j], qi_mul(a, b))
        return p_trim(out)

    def p_mod_monic(A, M):
        """Remainder of A mod monic polynomial M (with integer/Z_3 coeffs lifted to Qi)."""
        A = list(A)
        dm = len(M) - 1
        while len(A) - 1 >= dm:
            c = A[-1]
            deg = len(A) - 1
            if c != (0, 0):
                for j in range(dm):
                    A[deg - dm + j] = qi_sub(A[deg - dm + j], qi_mul(c, M[j]))
            A.pop()
        return p_trim(A if A else [(0, 0)])

    # Exact interpolation polynomials:
    # q(X) = X*(X+3)^2 = X^3 + 6X^2 + 9X
    # P_0(X) = X + 3 (deg 1), P_1(X) = P_0(q(X)) (deg 3), P_2(X) = P_1(q(X)) (deg 9), P_3(X) = P_2(q(X)) (deg 27)
    def poly_int_to_qi(f):
        return [(int(f[k]) % MOD, 0) for k in range(f.degree() + 1)]

    X = fmpz_poly([0, 1])
    q_poly = X * (X + 3) ** 2
    P_int = [X + 3]
    for _ in range(3):
        P_int.append(P_int[-1](q_poly))
    # Verify P_n(lam) == g_{3^n}(2 + lam) for n = 1, 2, 3!
    for n in range(1, 4):
        assert P_int[n] == minpoly_w(3**n)(X + 2), f"P_{n} != g(2+lam)!"

    # Evaluate F(lam_n) = phi^{n+1}(A_n) mod P_n(lam) for n = 1, 2, 3!
    inv2 = pow(2, -1, MOD)
    t_pows = [1, th, (th * th) % MOD]

    def eval_An_poly(T_vec, b_vec, m, P_mod_qi, frob_pow):
        # w = 2 + lam mod P_mod_qi
        w_p = [(2, 0), (1, 0)]
        wp = [[(1, 0)]]
        for _ in range(m - 1):
            wp.append(p_mod_monic(p_mul(wp[-1], w_p), P_mod_qi))
        V = [(0, 0)]
        for j in range(m):
            tc = (T_vec[3 * j] + T_vec[3 * j + 1] * t_pows[1] + T_vec[3 * j + 2] * t_pows[2]) % MOD
            bc = (b_vec[3 * j] + b_vec[3 * j + 1] * t_pows[1] + b_vec[3 * j + 2] * t_pows[2]) % MOD
            re_c = (tc * inv2) % MOD
            im_c = (bc * kv * inv2) % MOD
            if frob_pow % 2 == 1:
                im_c = (-im_c) % MOD
            term = [qi_mul((re_c, im_c), c) for c in wp[j]]
            V = p_add(V, term)
        return p_mod_monic(p_mul(V, V), P_mod_qi)

    # Base values: F(0) = A_0 = u^4, F(-3) = A_0^{-1} = conj(u^4)
    u_qi = (((t_pows[1] + t_pows[2]) * inv2) % MOD, (kv * inv2) % MOD)
    u2 = qi_mul(u_qi, u_qi)
    A0 = qi_mul(u2, u2)
    A0_inv = qi_conj(A0)

    # Perform exact CRT over Q_3(i)[X] using exact polynomial Bezout over Q[X].
    # Since X, P_0, P_1, P_2, P_3 are in Z[X] and pairwise coprime in Q[X], compute exact rational
    # inverse of D_{n-1}(X) mod P_n(X) ONCE via FLINT fmpq_poly.xgcd().
    def crt_step(F_cur, D_int, val_mod_P, P_n_int):
        """Lift F_cur mod D_int to F_new mod (D_int * P_n_int) matching val_mod_P mod P_n_int."""
        Dq = fmpq_poly([int(D_int[k]) for k in range(D_int.degree() + 1)])
        Pq = fmpq_poly([int(P_n_int[k]) for k in range(P_n_int.degree() + 1)])
        g_q, u_q, v_q = Dq.xgcd(Pq)  # u_q * Dq + v_q * Pq == 1!
        assert g_q == fmpq_poly([1])
        # Find common denominator denom = 3^e * coprime_part of u_q
        den = 1
        for k in range(u_q.degree() + 1):
            c = u_q[k]
            den = int(fmpz(den).lcm(fmpz(int(c.q))))
        v3 = 0
        rem_d = den
        while rem_d % 3 == 0:
            rem_d //= 3
            v3 += 1
        inv_rem = pow(rem_d, -1, MOD)
        # Scale u_q by 3^v3 so it is integral at 3: u_int = (3^v3 * u_q) mod MOD
        u_qi = [((int((u_q[k] * den).p) * inv_rem) % MOD, 0) for k in range(u_q.degree() + 1)]
        P_qi = poly_int_to_qi(P_n_int)
        D_qi = poly_int_to_qi(D_int)
        # diff = (val_mod_P - F_cur) mod P_n_int
        diff = p_mod_monic(p_sub(val_mod_P, F_cur), P_qi)
        # q = (diff * u_qi) mod P_qi  MUST be divisible by 3^v3 (integrality of Coleman series!)
        q_scaled = p_mod_monic(p_mul(diff, u_qi), P_qi)
        # Check exact divisibility by 3^v3!
        d3 = 3 ** v3
        q_exact = []
        for r0, r1 in q_scaled:
            assert r0 % d3 == 0 and r1 % d3 == 0, f"Coleman integrality division failed (v3={v3})!"
            q_exact.append(((r0 // d3) % MOD, (r1 // d3) % MOD))
        F_new = p_add(F_cur, p_mul(q_exact, D_qi))
        return F_new, D_int * P_n_int, v3

    # Build F through A_0, A_1, A_2 (degree 14 mod 3), then through A_3 (degree 41 mod 3)!
    D_cur = X
    F_cur = [A0]
    total_v3 = 0
    F_cur, D_cur, v = crt_step(F_cur, D_cur, [A0_inv], P_int[0])
    total_v3 += v

    F1_val = eval_An_poly(T3_D31, b3_D31, 3, poly_int_to_qi(P_int[1]), 2)
    F_cur, D_cur, v = crt_step(F_cur, D_cur, F1_val, P_int[1])
    total_v3 += v

    F2_val = eval_An_poly(T9_D31, b9_D31, 9, poly_int_to_qi(P_int[2]), 3)
    F_cur, D_cur, v = crt_step(F_cur, D_cur, F2_val, P_int[2])
    total_v3 += v

    jet14_from_A2 = [(c[0] % 3, c[1] % 3) for c in F_cur[:14]]
    expected14 = [
        (1, 0), (0, 1), (1, 0), (0, 1), (0, 1),
        (2, 2), (2, 1), (2, 0), (0, 2),
        (2, 1), (0, 0), (2, 0), (1, 1), (0, 0),
    ]
    assert jet14_from_A2 == expected14, f"14-term jet mismatch:\n{jet14_from_A2}\nvs\n{expected14}"
    print(f"5a. Forced 14-term Coleman jet from A_0,A_1,A_2 mod (3, lam^14) EXACT MATCH! (total v3 lost={total_v3})")

    F3_val = eval_An_poly(T27, b27, 27, poly_int_to_qi(P_int[3]), 4)
    # Check directly that A_3 mod (3, lam^27) matches all 14 forced terms BEFORE CRT!
    A3_mod3 = [(c[0] % 3, c[1] % 3) for c in F3_val[:27]]
    assert A3_mod3[:14] == jet14_from_A2, "A_3 fails to match all 14 forced terms from A_0,A_1,A_2!"

    F_cur, D_cur, v = crt_step(F_cur, D_cur, F3_val, P_int[3])
    total_v3 += v
    assert K_work - total_v3 >= 4, f"Insufficient guard precision: {K_work - total_v3}"
    assert D_cur.degree() == 41 and total_v3 == 4
    for exp,length in [(1,41),(2,14),(3,5),(4,2)]:
        assert all(D_cur[j]%(3**exp)==0 for j in range(length))
        assert D_cur[length]%(3**exp)!=0
    for divisor,target in [(X,[A0]),(P_int[0],[A0_inv]),(P_int[1],F1_val),
                           (P_int[2],F2_val),(P_int[3],F3_val)]:
        diff=p_mod_monic(p_sub(F_cur,target),poly_int_to_qi(divisor))
        assert all(x%3**(K_work-total_v3)==0 for pair in diff for x in pair)
    jet41 = [(c[0] % 3, c[1] % 3) for c in F_cur[:41]]
    expected41 = [
        (1, 0), (0, 1), (1, 0), (0, 1), (0, 1),
        (2, 2), (2, 1), (2, 0), (0, 2), (2, 1),
        (0, 0), (2, 0), (1, 1), (0, 0), (1, 0),
        (0, 1), (2, 1), (1, 1), (0, 0), (2, 2),
        (1, 2), (1, 0), (1, 2), (1, 2), (2, 2),
        (1, 2), (2, 0), (0, 2), (2, 0), (2, 2),
        (2, 1), (0, 1), (0, 0), (2, 0), (0, 1),
        (1, 1), (1, 2), (1, 2), (1, 2), (1, 0),
        (2, 1),
    ]
    assert jet41 == expected41, f"41-term jet mismatch!"
    mod9_14 = [(c[0] % 9, c[1] % 9) for c in F_cur[:14]]
    expected_mod9 = [(1, 6), (3, 7), (7, 0), (0, 7), (6, 4), (5, 8), (5, 7), (8, 3), (6, 5), (8, 4), (3, 6), (5, 0), (7, 4), (3, 6)]
    assert mod9_14 == expected_mod9, f"mod 9 mismatch: {mod9_14}"
    mod27_5 = [(c[0] % 27, c[1] % 27) for c in F_cur[:5]]
    assert mod27_5 == [(10, 24), (21, 16), (7, 9), (0, 25), (6, 13)]
    mod81_2 = [(c[0] % 81, c[1] % 81) for c in F_cur[:2]]
    assert mod81_2 == [(37, 78), (21, 16)]
    print("5b. Forced 41-term Coleman jet mod (3, lam^41) + mod 9 (14 terms) + mod 27 (5 terms) + mod 81 (2 terms): EXACT MATCH!")


def main():
    t0 = time.time()
    verify_two_prime_bezout()

    T27, b27, g27 = decompress_T27_b27()
    digest = sha256(";".join(",".join(map(str, v)) for v in (T27, b27)).encode()).hexdigest()
    assert digest == "63b7d3801c0e6e51477fe79d96a7cddfb6d8b2325214ad6bb5d12fac4e12b2cf", f"Digest mismatch: {digest}"
    print(f"2a. Decompressed (T_27, b_27) SHA-256 verified: {digest}")

    # Exact Pell identity T_27^2 + (2 + theta) * b_27^2 == 4 in E_3 (deg 81)!
    eT27 = vec_to_triples(T27, 27)
    eb27 = vec_to_triples(b27, 27)
    D_el = [fmpz_poly([-2]), fmpz_poly([-1]), fmpz_poly([0])]
    four_el = [fmpz_poly([4]), fmpz_poly([0]), fmpz_poly([0])]
    lhs = e_sub(e_mul(eT27, eT27, g27), e_mul(D_el, e_mul(eb27, eb27, g27), g27))
    assert lhs == four_el, "Degree-162 Pell identity failed!"
    print("2b. Exact degree-162 Pell identity T_27^2 + (2+theta)*b_27^2 == 4 in E_3: EXACT PASS!")

    # Exact square-root norm V_3 * sigma^9(V_3) * sigma^{18}(V_3) == V_2 AND N_{H_3/H_2}(A_3) == A_2!
    # Compute sigma^9(w) mod g27 where sigma(w) = w^2 - 2!
    W = fmpz_poly([0, 1])
    sig = W
    for _ in range(9):
        sig = (sig * sig - 2) % g27
    # Verify sigma^{27}(w) == w!
    sig18 = e_compose([sig, fmpz_poly([0]), fmpz_poly([0])], sig, g27)[0]
    sig27 = e_compose([sig18, fmpz_poly([0]), fmpz_poly([0])], sig, g27)[0]
    assert sig27 == W, "sigma^27 != id!"

    # Represent 2*V_3 = (eT27, eb27); then (2*V_3)*sig9(2*V_3)*sig18(2*V_3) == 8 * V_2 == 4 * (2*V_2)!
    twoV3 = (eT27, eb27)
    twoV3_s1 = (e_compose(eT27, sig, g27), e_compose(eb27, sig, g27))
    twoV3_s2 = (e_compose(twoV3_s1[0], sig, g27), e_compose(twoV3_s1[1], sig, g27))
    norm_twoV3 = h_mul(h_mul(twoV3, twoV3_s1, g27), twoV3_s2, g27)

    # Embed 2*V_2 from E_2 into E_3 via w_9 = w^3 - 3*w!
    w9 = (W**3 - 3 * W) % g27
    eT9_in_E3 = e_compose(vec_to_triples(T9_D31, 9), w9, g27)
    eb9_in_E3 = e_compose(vec_to_triples(b9_D31, 9), w9, g27)
    four_twoV2 = (e_scale_int(4, eT9_in_E3), e_scale_int(4, eb9_in_E3))
    assert norm_twoV3 == four_twoV2, "V_3 norm != V_2!"
    # Automatically implies N_{H_3/H_2}(A_3) = (N(V_3))^2 = V_2^2 = A_2!
    print("3. Exact degree-162 -> degree-54 norm V_3 * sigma^9(V_3) * sigma^{18}(V_3) == V_2 (hence N_{H_3/H_2}(A_3) == A_2): EXACT PASS!")

    verify_deg162_mod_9397(T27, b27)
    verify_coleman_41_interpolation(T27, b27)
    print(f"\nALL DEGREE-162 + 41-TERM COLEMAN CHECKS PASSED IN {time.time()-t0:.2f}s!")


if not __debug__:
    raise RuntimeError("Run without -O or PYTHONOPTIMIZE")

if __name__ == "__main__":
    main()
