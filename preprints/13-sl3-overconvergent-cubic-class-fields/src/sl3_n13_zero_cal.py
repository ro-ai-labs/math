import os as _os_p13
_HERE_P13 = _os_p13.path.dirname(_os_p13.path.abspath(__file__))
"""
Period normalization check for the quartic N = 13 (chi_4) overconvergent cocycle
on selected Z[i]-integral 2-cycles in Z_2(Gamma_0'(13) cap Gamma_0''(3), chi_4).
"""

import pickle
import sys
from fractions import Fraction
import numpy as np

sys.path.insert(0, _HERE_P13)
import sl3_ultrafast_up as su
import sl3_g0dbl_u3_probe as gp3
import sl3_p3_N13_chi4_lift as n13


def lll(B):
    B = [list(r) for r in B]
    n = len(B); m = len(B[0])
    def dot(u, v): return sum(a * b for a, b in zip(u, v))
    def gs(M):
        O = []; mu = [[0.0] * n for _ in range(n)]
        for i in range(n):
            v = [float(x) for x in M[i]]
            for j in range(i):
                d = dot(O[j], O[j])
                mu[i][j] = dot(M[i], O[j]) / d if d > 1e-30 else 0.0
                v = [v[k] - mu[i][j] * O[j][k] for k in range(m)]
            O.append(v)
        return O, mu
    k = 1
    while k < n:
        O, mu = gs(B)
        for j in range(k - 1, -1, -1):
            q = round(mu[k][j])
            if q != 0:
                B[k] = [B[k][i] - q * B[j][i] for i in range(m)]
                O, mu = gs(B)
        if dot(O[k], O[k]) >= (0.75 - mu[k][k - 1] ** 2) * dot(O[k - 1], O[k - 1]):
            k += 1
        else:
            B[k], B[k - 1] = B[k - 1], B[k]
            k = max(k - 1, 1)
    return B


def main():
    M_deg = int(sys.argv[1]) if len(sys.argv) > 1 else 14
    phi_path = f"{_HERE_P13}/Phi_G13_chi4_M{M_deg}.pkl"
    if not _os_p13.path.exists(phi_path):
        raise FileNotFoundError(f"Missing {phi_path}; run sl3_p3_N13_chi4_lift.py {M_deg} first.")
    Phi = pickle.load(open(phi_path, "rb"))
    data = n13.load_or_build_G13_data()
    orbits_G = data["orbits_G"]; cell_to_orbit = data["cell_to_orbit"]
    surv_list = list(data["surv"][4])
    imap4 = data["imap"][4]
    print("len(surv_list) =", len(surv_list))

    sh = Phi["sh"]; m15 = 3 ** 15; N = 13
    def coset_of_g(g): return (gp3.canon_mod_N(g[0], N)[0], gp3.coset_G0dbl3(g))
    def decompG(k, cell):
        oi, g, _ = su.canon_rep(k, cell); oidx, s_stab = cell_to_orbit[k][(oi, coset_of_g(g))]
        _, h_orb, cell_orb, _ = orbits_G[k][oidx]; gamma = su.mat_mul(g, su.mat_inv_sl3(su.mat_mul(h_orb, s_stab)))
        _, sgn = su.act_cell(k, gamma, cell_orb); return oidx, gamma, sgn

    n_f = len(orbits_G[4]); n_e = len(orbits_G[5])
    se_list = []; se_map = {}
    for ei in range(n_e):
        st = orbits_G[5][ei][3]
        if st is True or (isinstance(st, list) and all(s_ == (1, 0) for _, s_ in st)):
            se_map[ei] = len(se_list); se_list.append(ei)

    D1r = np.zeros((len(se_list), n_f), dtype=np.int64)
    D1i = np.zeros((len(se_list), n_f), dtype=np.int64)
    for fi in surv_list:
        cf = orbits_G[4][fi][2]
        for ek, ev in su.partial_W2({cf: Fraction(1)}).items():
            ei, ge, sge = decompG(5, ek)
            if ei in se_map:
                ch = n13.chi4_zi(ge[0][0]); iv = int(ev) * sge
                r = se_map[ei]
                D1r[r, fi] += iv * ch[0]; D1i[r, fi] += iv * ch[1]

    D1r_s = D1r[:, surv_list]; D1i_s = D1i[:, surv_list]
    ne_s = len(se_list); nf_s = len(surv_list)
    P = 1000000009
    I_p = pow(13, (P - 1) // 4, P)
    while (I_p * I_p) % P != P - 1:
        I_p = pow(I_p + 1, (P - 1) // 4, P)
    M_p = (D1r_s % P + I_p * (D1i_s % P)) % P
    piv_cols = []; row = 0
    for col in range(nf_s):
        pr = next((r for r in range(row, ne_s) if M_p[r, col] != 0), None)
        if pr is None: continue
        if pr != row: M_p[[row, pr]] = M_p[[pr, row]]
        inv = pow(int(M_p[row, col]), P - 2, P)
        M_p[row] = (M_p[row] * inv) % P
        for r in range(ne_s):
            if r != row and M_p[r, col] != 0:
                M_p[r] = (M_p[r] - int(M_p[r, col]) * M_p[row]) % P
        piv_cols.append(col); row += 1
    free_cols = [c for c in range(nf_s) if c not in set(piv_cols)]
    print(f"rank(D1) = {len(piv_cols)}, dim(Z_2) = {len(free_cols)}")

    r0, r1 = P, I_p; t0, t1 = 0, 1
    while r1 * r1 > P:
        q = r0 // r1; r0, r1 = r1, r0 - q * r1; t0, t1 = t1, t0 - q * t1
    u_p, v_p = r1, -t1
    def nearest_zi(x):
        qr = round(x * u_p / P); qi = round(-x * v_p / P)
        ar = x - qr * u_p + qi * v_p; ai = -qr * v_p - qi * u_p
        assert (ar + ai * I_p - x) % P == 0
        return ar, ai

    P0r = [(int(Phi["Phi_re"][oi][0]) // 3 ** sh) % m15 for oi in surv_list]
    P0i = [(int(Phi["Phi_im"][oi][0]) // 3 ** sh) % m15 for oi in surv_list]
    v0r = [int(data["v_re"][imap4[oi]]) % m15 for oi in surv_list]
    v0i = [int(data["v_im"][imap4[oi]]) % m15 for oi in surv_list]
    print("Exact check P0 == v0 on all 335 surviving faces:", P0r == v0r and P0i == v0i)

    cycles = []
    for fc in free_cols:
        for den in (1, 2, 3, 4, 6, 8, 12, 24):
            zr = np.zeros(nf_s, dtype=np.int64); zi = np.zeros(nf_s, dtype=np.int64)
            zr[fc] = den; ok = True
            for r, pc in enumerate(piv_cols):
                val = (-int(M_p[r, fc]) * den) % P
                if val == 0: continue
                ar, ai = nearest_zi(val)
                if abs(ar) > 200 or abs(ai) > 200: ok = False; break
                zr[pc] = ar; zi[pc] = ai
            if ok:
                if np.all(D1r_s @ zr - D1i_s @ zi == 0) and np.all(D1r_s @ zi + D1i_s @ zr == 0):
                    vr = sum(int(zr[j]) * v0r[j] - int(zi[j]) * v0i[j] for j in range(nf_s)) % m15
                    vi = sum(int(zr[j]) * v0i[j] + int(zi[j]) * v0r[j] for j in range(nf_s)) % m15
                    pr = sum(int(zr[j]) * P0r[j] - int(zi[j]) * P0i[j] for j in range(nf_s)) % m15
                    pi_ = sum(int(zr[j]) * P0i[j] + int(zi[j]) * P0r[j] for j in range(nf_s)) % m15
                    if vr or vi or pr or pi_:
                        cycles.append((den, (vr, vi), (pr, pi_), zr, zi))
                    break

    print(f"Found {len(cycles)} Z[i] 2-cycles with nonzero pairing!")
    m12 = 3 ** 12
    c13_inv = n13.z3i_inv_unit((9225389 % m12, 10675651 % m12), m12)
    scale_fac = n13.z3i_mul((48, 8), c13_inv, m12)  # 8*(6 + i) / C_13 mod 3^12
    for idx, (den, vv, pp, _, _) in enumerate(cycles):
        norm_p = n13.z3i_mul((pp[0] % m12, pp[1] % m12), scale_fac, m12)
        sr = norm_p[0] if norm_p[0] < m12 // 2 else norm_p[0] - m12
        si = norm_p[1] if norm_p[1] < m12 // 2 else norm_p[1] - m12
        print(f"  cyc[{idx:2d}] den={den:2d}: 8*(6+i)/C_13 * <Phi_0, z> = {sr} + {si}i mod 3^12")


if __name__ == "__main__":
    main()
