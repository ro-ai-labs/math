#!/usr/bin/env python3
"""Discovery Probe: Exact Holomorphic Elliptic-Unit Reciprocity Laws for M(a, c), M^(A)(a, c),
and Three-Term Cross-Traces on E_7 (D=-3) and E_{-4} (D=-4)!

Tests:
  1. On E_7 (D=-3, Z[omega]), for coprime a, c in Z[omega] with gcd(ac, 6) = 1:
       - M(a, c)     = sum_{P in ker[c]^*/+-} f(aP)/f(P)            (f = y/x)
       - M^{(A)}(a,c)= (1/2) sum_{U in A} sum_{P in ker[c]^*} f(aU+aP)/f(U+P)
       - Cauchy Residue Theorem on H_{a,c}(z) = f(az)*f(cz)/f(z):
         Check exact identity relating (M(a,c), M^{(A)}(a,c)) and (M(c,a), M^{(A)}(c,a))!
       - Also check if M^{(A)}(a, c) itself is in Z[omega] (or 3*Z[omega]!), its congruence mod c,
         and whether M(a, c) ALONE relates to M(c, a) or Sczech's elliptic Dedekind sum!
  2. On E_{-4} (D=-4, y^2 = x^3 + x, Z[i]), for odd coprime a, c in Z[i]:
       - Check f_1(z) = y/x (poles at O, T_1=(0,0)), f_2(z) = y/(x-i) (poles at O, T_2=(i,0)),
         f_3(z) = y/(x+i) (poles at O, T_3=(-i,0)):
       - Residue theorem on f_1(az) * f_2(cz) / f_3(z) -> DOES T_1, T_2, T_3 BREAK THE CANCELLATION
         AND PRODUCE A PURE 2-TERM EXACT RECIPROCITY LAW BETWEEN M_{f_1}(a, c) AND M_{f_2}(c, a)?!
  3. Three-term holomorphic reciprocity on E_7: sum of residues of f(az)*f(bz)*f(cz) dz = 0!
"""
from __future__ import annotations

import json
import math
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / ".pylibs"))

import mpmath as mp

from universal_cm_cross_trace_probe import weierstrass_setup, recognize_ok


def test_e7_reciprocity():
    mp.mp.dps = 120
    tau, _, eval_xy = weierstrass_setup(-3, 0, 7)
    omega = tau

    def eval_f(u):
        x, y = eval_xy(u)
        return y / x

    # The two points of A = {x=0} = ker(1 - omega)^* on C/(Z + Z*omega):
    # (1 - omega) * u in Z + Z*omega => u = 1/(1 - omega) and 2/(1 - omega)!
    u_A = [mp.mpf(1) / (1 - omega), mp.mpf(2) / (1 - omega)]
    for u in u_A:
        x_u, y_u = eval_xy(u)
        assert abs(x_u) < mp.mpf("1e-75") and abs(y_u**2 - 7) < mp.mpf("1e-75")

    def compute_M_and_MA(a_c, c_c, N_c):
        """Compute M(a,c) and M^{(A)}(a,c) directly over ker[c]^*."""
        # ker[c] = { (r + s*omega) / c : r, s } -> enumerate all N(c) distinct points mod Z + Z*omega!
        # Simpler: if c = u + w*omega with gcd(u, w) = 1, { m / c : m = 1..N(c)-1 } is ALL of ker[c]^*!
        M_sum = mp.mpc(0)
        MA_sum = mp.mpc(0)
        for m in range(1, N_c):
            P = mp.mpf(m) / c_c
            M_sum += eval_f(a_c * P) / eval_f(P)
            for U in u_A:
                MA_sum += eval_f(a_c * (U + P)) / eval_f(U + P)
        return M_sum / 2, MA_sum / 2

    # Pairs of coprime Eisenstein primes (a, c) with gcd(N(a)*N(c), 6) = 1:
    # (2, 1) -> N=7? No: 3^2 - 3 + 1 = 7 -> (3, 1); (4, 1) -> N=13; (5, 1) -> N=21 (div by 3);
    # (5, 2) -> 25 - 10 + 4 = 19; (6, 1) -> N=31; (7, 3) -> 49 - 21 + 9 = 37; (7, 1) -> N=43.
    primes_e = [
        ((3, 1), 7),
        ((4, 1), 13),
        ((5, 2), 19),
        ((6, 1), 31),
        ((7, 3), 37),
    ]

    print("=== 1. E_7 (D=-3) RESIDUE RECIPROCITY ON H_{a,c}(z) = f(az)*f(cz)/f(z) ===")
    for i in range(len(primes_e)):
        for j in range(i + 1, len(primes_e)):
            (a0, a1), Na = primes_e[i]
            (c0, c1), Nc = primes_e[j]
            a_c = a0 + a1 * omega
            c_c = c0 + c1 * omega
            M_ac, MA_ac = compute_M_and_MA(a_c, c_c, Nc)
            M_ca, MA_ca = compute_M_and_MA(c_c, a_c, Na)

            # Check integrality of M and MA in Z[omega]!
            ok_M_ac, m0, m1, rM = recognize_ok(M_ac, -3)
            ok_MA_ac, ma0, ma1, rMA = recognize_ok(MA_ac, -3)
            ok_M_ca, mc0, mc1, _ = recognize_ok(M_ca, -3)
            ok_MA_ca, mac0, mac1, _ = recognize_ok(MA_ca, -3)

            # Residue sum of H_{a,c}(z) = f(az)*f(cz)/f(z):
            # At z=0: -1/(a*c)
            # At z in A (2 points): each has f(az)~1/(2*a*h), f(cz)~1/(2*c*h), f(z)~1/(2*h) -> residue = 1/(2*a*c) * 2 = +1/(a*c)!
            #   WAIT A SECOND!! -1/(a*c) + 1/(a*c) == 0 !! ZERO CONSTANT TERM!!
            # At ker[c]^*: (-2/c) * M(a, c)
            # At ker[a]^*: (-2/a) * M(c, a)
            # At A + ker[c]^*: (+1/c) * M^{(A)}(a, c)
            # At A + ker[a]^*: (+1/a) * M^{(A)}(c, a)
            # WAIT: check sign of residue at U + P for U in A!
            # Near z = U + P + h: cz = cU + cP + ch = cU + ch (mod Lambda)
            # Wait: cU = +/- U depending on c mod (1-omega)!!
            # Since f(-z) = -f(z) and x(U)=0, y(-U) = -y(U), near BOTH U_+ and U_-:
            # x(U + h) = 2 y(U) h => f(U + h) = y(U) / (2 y(U) h) = +1 / (2h) ALWAYS!
            # So Res_{U+P} f(cz) = +1/(2c) ALWAYS!
            res_total = (-2 * M_ac + MA_ac) / c_c + (-2 * M_ca + MA_ca) / a_c
            # Also check pure M reciprocity ratio Q(a, c) = (2*a*M_ac + 2*c*M_ca + 1) / (a*c)
            Q_ac = (2 * a_c * M_ac + 2 * c_c * M_ca + 1) / (a_c * c_c)
            ok_Q, q0, q1, _ = recognize_ok(Q_ac, -3)
            print(
                f"  a=({a0},{a1})[N={Na:2d}], c=({c0},{c1})[N={Nc:2d}]: "
                f"M_ac=({m0:4d},{m1:4d}) MA_ac=({ma0:4d},{ma1:4d}) [int={ok_MA_ac}] | "
                f"RESIDUE_SUM={float(abs(res_total)):.2e} | "
                f"Q=({q0},{q1}) (|Q|={float(abs(Q_ac)):.2f})"
            )


def test_j1728_pure_reciprocity():
    """Test E_{-4}: y^2 = x^3 + x (j = 1728, Z[i]) with f_1 = y/x, f_2 = y/(x-i), f_3 = y/(x+i)!"""
    mp.mp.dps = 120
    tau, _, eval_xy = weierstrass_setup(-4, 1, 0)
    ii = mp.mpc(0, 1)

    # 2-torsion points on C/(Z + Z*i):
    # u = 1/2, i/2, (1+i)/2 -> identify which gives x=0, x=+i, x=-i!
    t_pts = [mp.mpf("0.5"), ii / 2, (1 + ii) / 2]
    T_map = {}
    for u in t_pts:
        xu, yu = eval_xy(u)
        assert abs(yu) < mp.mpf("1e-75")
        if abs(xu) < mp.mpf("1e-75"):
            T_map["0"] = u
        elif abs(xu - ii) < mp.mpf("1e-75"):
            T_map["+i"] = u
        elif abs(xu + ii) < mp.mpf("1e-75"):
            T_map["-i"] = u
    assert len(T_map) == 3

    def f0(u):
        x, y = eval_xy(u)
        return y / x

    def fp(u):
        x, y = eval_xy(u)
        return y / (x - ii)

    def fm(u):
        x, y = eval_xy(u)
        return y / (x + ii)

    # Check how translation by T_0, T_{+i}, T_{-i} transforms f0, fp, fm!
    u_test = mp.mpc("0.13", "0.29")
    print("\n=== 2. E_{-4} (j=1728, Z[i]) 2-TORSION EQUIVARIANCE & PURE RECIPROCITY ===")
    for name, fn in [("f0=y/x", f0), ("fp=y/(x-i)", fp), ("fm=y/(x+i)", fm)]:
        r0 = fn(u_test + T_map["0"]) / fn(u_test)
        rp = fn(u_test + T_map["+i"]) / fn(u_test)
        rm = fn(u_test + T_map["-i"]) / fn(u_test)
        # Also check fn(u + T) * fn(u)
        p0 = fn(u_test + T_map["0"]) * fn(u_test)
        pp = fn(u_test + T_map["+i"]) * fn(u_test)
        pm = fn(u_test + T_map["-i"]) * fn(u_test)
        print(
            f"  {name:10s}: f(z+T0)/f={mp.nstr(r0, 6)} | "
            f"f(z+T+i)/f={mp.nstr(rp, 6)} | f(z+T+i)*f={mp.nstr(pp, 6)}"
        )

    # NOW TEST RESIDUE THEOREM ON H(z) = f0(a*z) * fp(c*z) / fm(z) for odd coprime Gaussian primes a, c!
    # Wait: pick a == 1 mod 2, c == 1 mod 2 (so a, c fix ALL three 2-torsion points T_0, T_{+i}, T_{-i} individually?
    # Careful: in Z[i], E[2] = Z[i]/(2): (1+i) fixes T_0=(1+i)/2? Wait: a = 1 + 2*beta fixes EVERY 2-torsion point!)
    # Check Gaussian primes a == 1 mod 2:
    # (1, 2) -> N=5 (1+2i == 1 mod 2? No, 2i == 0 mod 2, so 1+2i == 1 mod 2! YES!)
    # (3, 2) -> N=13 (3+2i == 1 mod 2!)
    # (1, 4) -> N=17 (1+4i == 1 mod 2!)
    # (5, 2) -> N=29 (5+2i == 1 mod 2!)
    # (3, 4)? N=25 (not prime), (5, 4) -> N=41 (5+4i == 1 mod 2!)
    g_primes = [((1, 2), 5), ((3, 2), 13), ((1, 4), 17), ((5, 2), 29)]

    def eval_mixed_sum(fn_num, fn_den, a_c, c_c, N_c):
        # sum_{P in ker[c]^*/+-} fn_num(a*P) / fn_den(P)
        s = mp.mpc(0)
        for m in range(1, N_c):
            P = mp.mpf(m) / c_c
            s += fn_num(a_c * P) / fn_den(P)
        return s / 2

    print("\n  Testing H(z) = f0(a*z) * fp(c*z) / fm(z) (and same-function f0(a*z)*f0(c*z)/f0(z)):")
    for idx1 in range(len(g_primes)):
        for idx2 in range(idx1 + 1, len(g_primes)):
            (a0, a1), Na = g_primes[idx1]
            (c0, c1), Nc = g_primes[idx2]
            a_c = a0 + a1 * ii
            c_c = c0 + c1 * ii

            # Compute M_{f0}(a, c), M_{f0}(c, a)
            M0_ac = eval_mixed_sum(f0, f0, a_c, c_c, Nc)
            M0_ca = eval_mixed_sum(f0, f0, c_c, a_c, Na)
            ok0a, x0, y0, _ = recognize_ok(M0_ac, -4)
            ok0c, x1, y1, _ = recognize_ok(M0_ca, -4)

            # Compute cross-function sums appearing in Res(f0(az)*fp(cz)/fm(z)):
            # Poles of f0(az): ker[a] (res -1/a) and T0 + ker[a] (res +1/a)
            # Poles of fp(cz): ker[c] (res -1/c) and T+i + ker[c] (res +1/c)
            # Zeros of fm(z): T0 and T+i!
            #   WAIT A SECOND!! At z = T0 + P (P in ker[a]*): fm(T0 + P) is finite, fp(cT0+cP) is finite!
            #   At z = T0 (P=0): f0(az) has pole, fm(z) has ZERO -> DOUBLE POLE? Wait: fp(cz) has ZERO at T0!!
            #   Let's check ALL residues numerically!
            # Simpler: test M_{f0/fm}(a, c) and M_{fp/fm}(c, a)!
            S_ac = eval_mixed_sum(f0, fm, a_c, c_c, Nc)  # sum f0(aP)/fm(P) over ker[c]^*/+-
            S_ca = eval_mixed_sum(fp, fm, c_c, a_c, Na)  # sum fp(cP)/fm(P) over ker[a]^*/+-
            # Check shifted sums at T0 and T+i!
            # Wait: check what S_ac and S_ca are in Z[i]!
            okSa, sa0, sa1, rSa = recognize_ok(S_ac, -4)
            okSc, sc0, sc1, rSc = recognize_ok(S_ca, -4)

            # Check pure M0(a, c) / c + M0(c, a) / a!!
            rec0 = (2 * a_c * M0_ac + 2 * c_c * M0_ca + 1) / (a_c * c_c)
            okR0, r0, r1, _ = recognize_ok(rec0, -4)
            print(
                f"  a={a0}+{a1}i[N={Na:2d}], c={c0}+{c1}i[N={Nc:2d}]: "
                f"M0(a,c)=({x0:4d},{y0:4d}) M0(c,a)=({x1:4d},{y1:4d}) | "
                f"Q0=({r0:3d},{r1:3d}) [int={okR0}] | "
                f"S_ac_int={okSa}({sa0},{sa1}) S_ca_int={okSc}({sc0},{sc1})"
            )


if __name__ == "__main__":
    test_e7_reciprocity()
    test_j1728_pure_reciprocity()
