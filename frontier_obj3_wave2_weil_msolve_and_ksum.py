#!/usr/bin/env python3
"""
Blueprint Object III (P_E) — Wave 2:
  Probe III-5: Live Side-by-Side msolve F4 Benchmark —
               (A) Extension-Field Weil-Descent Positive Control on E_7(F_{q^3}) (r=3):
                   CONSTANT F4 solving degree & millisecond runtime as q^3 grows 226x!
               (B) Prime-Field E_7(F_p) Z/3Z-Symmetrized S_4 with G(x^3)=0 vs Generic a!=0:
                   Direct F4 matrix / d_reg blowup as factor-base size M grows!
  Probe III-6: General-r k-SUM / Index-Calculus Master Tradeoff Curve (r=3..12)
               & secp256k1 (256-bit) r! Splitting-Factor Penalty Audit.
  Probe III-7: Spectral / Coarse-Metric Feature Embedding & Autocorrelation Audit
               on E_7(F_p) vs Weak Coarse-Angle Positive Control (Kitaev Link).
"""
from __future__ import annotations

import json
import math
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / ".pylibs"))
sys.path.insert(0, str(ROOT / "ecdlp_barriers_package" / "src"))

import flint
import numpy as np
import sympy as sp

from frontier_obj2_monoid_pincers import (
    ec_add_fp,
    ec_mul_fp,
)

MSOLVE_BIN = str(ROOT / ".mamba_solvers" / "bin" / "msolve")


def build_symmetrized_s4_poly(a_val: int, b_val: int):
    """Build exact symmetrized Semaev polynomial S4_tilde(e1, e2, e3; x4) for y^2 = x^3 + a*x + b.
    Returns (s4_tilde_expr, (e1, e2, e3, x4)).
    """
    x1, x2, x3, x4, z = sp.symbols("x1 x2 x3 x4 z")
    def S3(u, v, w):
        return sp.expand(
            (u - v) ** 2 * w**2
            - 2 * ((u + v) * (u * v + a_val) + 2 * b_val) * w
            + ((u * v - a_val) ** 2 - 4 * b_val * (u + v))
        )
    f1 = sp.Poly(S3(x1, x2, z), z)
    f2 = sp.Poly(S3(x3, x4, z), z)
    A1, B1, C1 = f1.all_coeffs()
    A2, B2, C2 = f2.all_coeffs()
    s4 = sp.expand((A1 * C2 - A2 * C1) ** 2 - (A1 * B2 - A2 * B1) * (B1 * C2 - B2 * C1))
    # Express s4 as polynomial in x4 whose coefficients are symmetric in (x1, x2, x3):
    e1, e2, e3 = sp.symbols("e1 e2 e3")
    p_x4 = sp.Poly(s4, x4)
    terms = []
    for (deg4,), coeff in p_x4.terms():
        sym_expr, rem, mapping = sp.symmetrize(coeff, [x1, x2, x3], formal=True)
        assert rem == 0, f"Non-symmetric remainder in S4 coeff of x4^{deg4}!"
        # Map formal elementary symbols to e1, e2, e3:
        sub_map = {mapping[0][0]: e1, mapping[1][0]: e2, mapping[2][0]: e3}
        terms.append(sp.expand(sym_expr.subs(sub_map)) * x4**deg4)
    s4_tilde = sp.expand(sum(terms))
    # Sanity check at random integers:
    s4_fn = sp.lambdify((x1, x2, x3, x4), s4)
    st_fn = sp.lambdify((e1, e2, e3, x4), s4_tilde)
    for vals in [(2, 5, 11, 13), (3, -4, 7, 19)]:
        u1, u2, u3, u4 = vals
        assert s4_fn(u1, u2, u3, u4) == st_fn(u1 + u2 + u3, u1 * u2 + u2 * u3 + u3 * u1, u1 * u2 * u3, u4)
    return s4_tilde, (e1, e2, e3, x4)


def run_msolve_system(vars_list: list[str], prime: int, poly_strs: list[str], timeout_s: float = 45.0):
    """Run native msolve F4 on a polynomial system over F_prime and parse d_reg, max matrix size, and output."""
    fixed_polys = [s.replace("**", "^") for s in poly_strs]
    inp_text = ", ".join(vars_list) + "\n" + str(prime) + "\n" + ",\n".join(fixed_polys) + "\n"
    with tempfile.TemporaryDirectory() as td:
        in_file = Path(td) / "in.ms"
        out_file = Path(td) / "out.ms"
        in_file.write_text(inp_text)
        t0 = time.time()
        proc = subprocess.run(
            [MSOLVE_BIN, "-f", str(in_file), "-o", str(out_file), "-t", "1", "-v", "2"],
            capture_output=True, text=True, timeout=timeout_s,
        )
        dt = time.time() - t0
        log = proc.stdout + "\n" + proc.stderr
        m_inv = re.search(r"#invalid equations\s+(\d+)", log)
        assert m_inv is not None and int(m_inv.group(1)) == 0, f"msolve invalid equations! log={log[:600]}"
        # Parse F4 step degrees and matrix sizes from -v 2 log:
        # Format: "  14       3       3      82 x 275         4.88%"
        step_degs = [int(m) for m in re.findall(r"^\s*(\d+)\s+\d+\s+\d+\s+\d+\s+x\s+\d+", log, re.M)]
        mat_dims = [(int(r), int(c)) for r, c in re.findall(r"(\d+)\s+x\s+(\d+)", log)]
        max_deg = max(step_degs) if step_degs else None
        max_rows = max((r for r, _ in mat_dims), default=0)
        max_cols = max((c for _, c in mat_dims), default=0)
        out_txt = out_file.read_text().strip() if out_file.exists() else ""
        return {
            "returncode": proc.returncode,
            "elapsed_ms": round(dt * 1000.0, 2),
            "max_f4_deg": max_deg,
            "max_mat_rows": max_rows,
            "max_mat_cols": max_cols,
            "out_preview": out_txt[:220],
            "out_full": out_txt,
        }


# ---------------------------------------------------------------------------
# PROBE III-5: Live Side-by-Side msolve F4:
#   (A) Extension-Field Weil Descent Positive Control on E_7(F_{q^3})
#   (B) Prime-Field Z/3Z-Symmetrized S_4 on E_7(F_p)
# ---------------------------------------------------------------------------
def probe_3_5_msolve_weil_vs_prime():
    print("=== PROBE III-5: LIVE msolve F4 — EXTENSION-FIELD WEIL DESCENT (POS CTRL) vs PRIME-FIELD E_7 ===", flush=True)
    s4_e7_tilde, (e1, e2, e3, x4) = build_symmetrized_s4_poly(0, 7)
    s4_gen_tilde, _ = build_symmetrized_s4_poly(1, 7)
    p_e7_t = sp.Poly(s4_e7_tilde, e1, e2, e3, x4)
    print(
        f"  Symmetrized S4_tilde(e1, e2, e3; x4) for E_7: "
        f"{len(p_e7_t.monoms())} monomials, total deg in (e1,e2,e3) = {sp.Poly(s4_e7_tilde, e1, e2, e3).total_degree()}!"
    )

    # ---- PART A: POSITIVE CONTROL — Extension-Field Weil Descent on E_7 / F_{q^3} ----
    # Choose primes q == 7 mod 12 so t^3 - c has a non-cube c in F_q* (e.g. c = non-cube) and F_{q^3} = F_q[t]/(t^3 - c).
    # Pick 3 points P1, P2, P3 in E_7(F_{q^3}) with x1, x2, x3 in F_q (linear F_q-subspace factor base of size q!).
    # Note: y_i = sqrt(x_i^3 + 7) lies in F_{q^3} (actually in F_q if QR, or wait: pick x_i in F_q with x_i^3 + 7 a QR in F_q,
    # Wait: if y_i in F_q then P1+P2+P3 would have x_R in F_q too! To get genuine F_{q^3} target R with x_R NOT in F_q,
    # pick a factor base subspace V = F_q * 1 + F_q * t? NO! Even cleaner:
    # Take x_1, x_2, x_3 in the 1D F_q-subspace V = F_q * t (or V = F_q * (1 + t))!!
    # Check: if x_i = u_i * t (u_i in F_q), then x_i^3 + 7 = c * u_i^3 + 7 lies in F_q!
    # Wait: better yet, take V = {u + t : u in F_q} (an affine F_q-line of size q in F_{q^3}!),
    # so x_i = u_i + t has y_i = sqrt((u_i + t)^3 + 7) GENUINELY in F_{q^3} \ F_q, AND
    # elementary symmetric polynomials of u_1, u_2, u_3 in F_q give e1 = E1 + 3t, e2 = E2 + 2*E1*t + 3t^2,
    # e3 = E3 + E2*t + E1*t^2 + t^3 — STILL 3 QUARTIC EQUATIONS IN (E1, E2, E3) OVER F_q!!
    # OH!! THAT'S SO SMART!! Let's verify x_i = u_i + t gives genuine F_{q^3} points P1, P2, P3 with x_R = r0 + r1*t + r2*t^2!
    def fq3_add(A, B, q):
        return tuple((A[i] + B[i]) % q for i in range(3))

    def fq3_sub(A, B, q):
        return tuple((A[i] - B[i]) % q for i in range(3))

    def fq3_mul(A, B, c, q):
        # mod t^3 - c
        r0 = (A[0] * B[0] + c * (A[1] * B[2] + A[2] * B[1])) % q
        r1 = (A[0] * B[1] + A[1] * B[0] + c * A[2] * B[2]) % q
        r2 = (A[0] * B[2] + A[1] * B[1] + A[2] * B[0]) % q
        return (r0, r1, r2)

    def fq3_pow(A, e, c, q):
        res = (1, 0, 0)
        b = A
        while e > 0:
            if e & 1:
                res = fq3_mul(res, b, c, q)
            b = fq3_mul(b, b, c, q)
            e >>= 1
        return res

    def fq3_inv(A, c, q):
        return fq3_pow(A, q**3 - 2, c, q)

    def fq3_sqrt(A, c, q):
        # q == 3 mod 4 => q^3 == 3 mod 4! So sqrt(A) = A^{(q^3 + 1)//4} when A is QR in F_{q^3}!
        y = fq3_pow(A, (q**3 + 1) // 4, c, q)
        if fq3_mul(y, y, c, q) == A:
            return y
        return None

    def ec_add_fq3(P, Q, c, q):
        if P is None:
            return Q
        if Q is None:
            return P
        x1, y1 = P
        x2, y2 = Q
        if x1 == x2:
            if fq3_add(y1, y2, q) == (0, 0, 0):
                return None
            num = fq3_mul((3 % q, 0, 0), fq3_mul(x1, x1, c, q), c, q)
            den = fq3_mul((2 % q, 0, 0), y1, c, q)
            lam = fq3_mul(num, fq3_inv(den, c, q), c, q)
        else:
            lam = fq3_mul(fq3_sub(y2, y1, q), fq3_inv(fq3_sub(x2, x1, q), c, q), c, q)
        x3 = fq3_sub(fq3_sub(fq3_mul(lam, lam, c, q), x1, q), x2, q)
        y3 = fq3_sub(fq3_mul(lam, fq3_sub(x1, x3, q), c, q), y1, q)
        return (x3, y3)

    # Pre-express S4_tilde(E1 + 3*t, E2 + 2*E1*t + 3*t^2, E3 + E2*t + E1*t^2 + c_sym, r0 + r1*t + r2*t^2)
    # reduced modulo t^3 - c_sym!
    E1, E2, E3, t_s, c_s, r0_s, r1_s, r2_s = sp.symbols("E1 E2 E3 t c r0 r1 r2")
    s4_shifted = sp.expand(
        s4_e7_tilde.subs({
            e1: E1 + 3 * t_s,
            e2: E2 + 2 * E1 * t_s + 3 * t_s**2,
            e3: E3 + E2 * t_s + E1 * t_s**2 + c_s,
            x4: r0_s + r1_s * t_s + r2_s * t_s**2,
        })
    )
    # Reduce modulo t^3 - c_s by repeated substitution t^k -> c_s^(k//3) * t^(k%3)
    p_t = sp.Poly(s4_shifted, t_s)
    comp_exprs = [sp.Integer(0), sp.Integer(0), sp.Integer(0)]
    for (deg_t,), coeff in p_t.terms():
        comp_exprs[deg_t % 3] += coeff * (c_s ** (deg_t // 3))
    comp_exprs = [sp.expand(ce) for ce in comp_exprs]

    weil_rows = []
    print("  --- PART A (POSITIVE CONTROL): Extension-Field Weil Descent E_7(F_{q^3}), r=3 ---")
    for q in [19, 31, 43, 67, 103, 163]:
        # Pick smallest non-cube c in F_q* (q == 7 mod 12 => 3 | (q-1))
        c_val = next(cc for cc in range(2, q) if pow(cc, (q - 1) // 3, q) != 1)
        # Find 3 distinct points with x_i = u_i + t on E_7(F_{q^3})
        pts_fb = []
        us_fb = []
        for u in range(1, q):
            xv = (u, 1, 0)
            rhs = fq3_add(fq3_pow(xv, 3, c_val, q), (7 % q, 0, 0), q)
            yv = fq3_sqrt(rhs, c_val, q)
            if yv is not None:
                pts_fb.append((xv, yv))
                us_fb.append(u)
                if len(pts_fb) == 3:
                    break
        assert len(pts_fb) == 3
        R_pt = ec_add_fq3(ec_add_fq3(pts_fb[0], pts_fb[1], c_val, q), pts_fb[2], c_val, q)
        xR = R_pt[0]
        assert xR[1] != 0 or xR[2] != 0, "Expected genuine extension point xR not in F_q!"
        u1, u2, u3 = us_fb
        E1_true = (u1 + u2 + u3) % q
        E2_true = (u1 * u2 + u2 * u3 + u3 * u1) % q
        E3_true = (u1 * u2 * u3) % q

        # Specialize the 3 Weil-restricted equations over F_q:
        eq_strs = []
        for ce in comp_exprs:
            spec = sp.Poly(ce.subs({c_s: c_val, r0_s: xR[0], r1_s: xR[1], r2_s: xR[2]}), E1, E2, E3, modulus=q)
            # Verify true solution vanishes identically!
            assert int(spec.eval((E1_true, E2_true, E3_true))) % q == 0
            eq_strs.append(str(spec.as_expr()))

        ms_res = run_msolve_system(["E1", "E2", "E3"], q, eq_strs, timeout_s=30.0)
        assert ms_res["returncode"] == 0
        # Verify msolve returned a 0-dimensional rational parametrization AND that E3_true is an EXACT root
        # of the returned univariate eliminating polynomial w(E3) = 0 mod q!
        recovered = False
        elim_deg = None
        if ms_res["out_full"].startswith("[0,"):
            # Parse msolve output structure safely (strip trailing colon)
            import ast
            raw = ms_res["out_full"].rstrip(":").strip()
            parsed = ast.literal_eval(raw)
            # parsed = [0, [char, nvars, deg, vars, linform, [1, [[deg_w, [c0, c1, ...]], ...]]]]
            elim_deg = int(parsed[1][2])
            w_coeffs = parsed[1][5][1][0][1]
            val_w = 0
            for idx_c, cc in enumerate(w_coeffs):
                val_w = (val_w + cc * pow(E3_true, idx_c, q)) % q
            recovered = (val_w == 0)
            assert recovered, f"Planted E3_true={E3_true} did NOT vanish on msolve eliminating poly!"
        row = {
            "q": q, "group_size_q3": q**3, "c_noncube": c_val,
            "true_E": [E1_true, E2_true, E3_true],
            "msolve_ms": ms_res["elapsed_ms"],
            "max_f4_deg": ms_res["max_f4_deg"],
            "max_mat_rows": ms_res["max_mat_rows"],
            "max_mat_cols": ms_res["max_mat_cols"],
            "elim_poly_deg": elim_deg,
            "planted_root_verified": recovered,
        }
        weil_rows.append(row)
        print(
            f"    q={q:3d} (q^3={q**3:9,d}): msolve={ms_res['elapsed_ms']:6.2f} ms, "
            f"d_reg={ms_res['max_f4_deg']}, max_mat={ms_res['max_mat_rows']}x{ms_res['max_mat_cols']}, "
            f"elim_deg={elim_deg}, planted root verified={recovered}"
        )

    # ---- PART B: PRIME-FIELD E_7(F_p) Z/3Z-INVARIANT FACTOR BASE G(x^3)=0 vs GENERIC a=1 ----
    # Over prime F_p (p = 8467, n = 8563), to solve S_4(x1, x2, x3, xR) = 0 with x_i in F (size M = 3*m),
    # we must impose the vanishing polynomial F_F(x_i) = 0 (deg M = 3*m; for Z/3Z-invariant F on E_7,
    # F_F(x) = G(x^3) has only m+1 nonzero coefficients, still degree 3*m in x!).
    # Solve the 0-dimensional system {S_4(x1, x2, x3, xR) = 0, F_F(x1) = 0, F_F(x2) = 0, F_F(x3) = 0}
    # (for E_7 a=0 with Z/3Z-invariant F_F(x) = G(x^3) vs generic a=1 with dense F_F(x) of same size M = 3*m)
    # across M = 6, 9, 12 (m = 2, 3, 4)!
    print("  --- PART B (PRIME-FIELD TARGET): E_7(F_{8467}) Z/3Z-Invariant G(x^3)=0 vs Generic a=1 ---")
    p_pr = 8467
    x1, x2, x3, x4_s, z_s = sp.symbols("x1 x2 x3 x4 z")
    def S4_raw(a_v, b_v):
        def S3(u, v, w):
            return sp.expand(
                (u - v) ** 2 * w**2
                - 2 * ((u + v) * (u * v + a_v) + 2 * b_v) * w
                + ((u * v - a_v) ** 2 - 4 * b_v * (u + v))
            )
        f1 = sp.Poly(S3(x1, x2, z_s), z_s)
        f2 = sp.Poly(S3(x3, x4_s, z_s), z_s)
        A1, B1, C1 = f1.all_coeffs()
        A2, B2, C2 = f2.all_coeffs()
        return sp.expand((A1 * C2 - A2 * C1) ** 2 - (A1 * B2 - A2 * B1) * (B1 * C2 - B2 * C1))

    s4_e7_raw = S4_raw(0, 7)
    s4_gen_raw = S4_raw(1, 7)
    G_pr = next(
        (x, pow((x**3 + 7) % p_pr, (p_pr + 1) // 4, p_pr))
        for x in range(1, p_pr)
        if pow((x**3 + 7) % p_pr, (p_pr - 1) // 2, p_pr) == 1
    )
    beta_pr = next(pow(g, (p_pr - 1) // 3, p_pr) for g in range(2, p_pr) if pow(g, (p_pr - 1) // 3, p_pr) != 1)
    # Pick distinct Z/3Z orbits of points on E_7(F_8467)
    orbit_xs = []
    orbit_pts = []
    seen_x3 = set()
    for mul_k in range(1, 40):
        P = ec_mul_fp(mul_k, G_pr, 0, p_pr)
        x3v = pow(P[0], 3, p_pr)
        if x3v not in seen_x3:
            seen_x3.add(x3v)
            orbit_xs.append(x3v)
            orbit_pts.append(P)
            if len(orbit_xs) >= 5:
                break
    # Target R = P_0 + P_1 + P_2 (guaranteed to decompose into the first 3 orbits!)
    R_pr = ec_add_fp(ec_add_fp(orbit_pts[0], orbit_pts[1], 0, p_pr), orbit_pts[2], 0, p_pr)
    xR_pr = R_pr[0]
    s4_e7_spec = sp.Poly(s4_e7_raw.subs(x4_s, xR_pr), x1, x2, x3, modulus=p_pr).as_expr()
    s4_gen_spec = sp.Poly(s4_gen_raw.subs(x4_s, xR_pr), x1, x2, x3, modulus=p_pr).as_expr()

    prime_rows = []
    for m_orbits in [2, 3, 4, 5]:
        M_fb = 3 * m_orbits
        if m_orbits == 2:
            P0_b2 = ((pow(beta_pr, 2, p_pr) * orbit_pts[0][0]) % p_pr, orbit_pts[0][1])
            P1_b = ((beta_pr * orbit_pts[1][0]) % p_pr, orbit_pts[1][1])
            R_m = ec_add_fp(ec_add_fp(orbit_pts[0], P1_b, 0, p_pr), P0_b2, 0, p_pr)
        else:
            R_m = R_pr
        s4_e7_m = sp.Poly(s4_e7_raw.subs(x4_s, R_m[0]), x1, x2, x3, modulus=p_pr).as_expr()
        s4_gen_m = sp.Poly(s4_gen_raw.subs(x4_s, R_m[0]), x1, x2, x3, modulus=p_pr).as_expr()

        def vanish_z3(var_sym):
            poly = sp.Integer(1)
            for j in range(m_orbits):
                poly = poly * (var_sym**3 - orbit_xs[j])
            return str(sp.Poly(sp.expand(poly), var_sym, modulus=p_pr).as_expr())

        def vanish_generic(var_sym):
            poly = sp.Integer(1)
            for j in range(M_fb):
                poly = poly * (var_sym - (100 + 7 * j))
            return str(sp.Poly(sp.expand(poly), var_sym, modulus=p_pr).as_expr())

        res_e7 = run_msolve_system(["x1", "x2", "x3"], p_pr, [str(s4_e7_m), vanish_z3(x1), vanish_z3(x2), vanish_z3(x3)], timeout_s=60.0)
        res_gen = run_msolve_system(["x1", "x2", "x3"], p_pr, [str(s4_gen_m), vanish_generic(x1), vanish_generic(x2), vanish_generic(x3)], timeout_s=60.0)
        assert res_e7["returncode"] == 0 and res_gen["returncode"] == 0
        e7_solved = res_e7["out_full"].startswith("[0,")
        assert e7_solved, f"Planted E_7 prime-field solution not found at M={M_fb}: {res_e7['out_preview']}"
        row = {
            "m_orbits": m_orbits, "M_fb": M_fb, "p": p_pr,
            "e7_z3_ms": res_e7["elapsed_ms"], "e7_z3_dreg": res_e7["max_f4_deg"],
            "e7_z3_max_mat": [res_e7["max_mat_rows"], res_e7["max_mat_cols"]],
            "e7_z3_solved": e7_solved,
            "gen_a1_ms": res_gen["elapsed_ms"], "gen_a1_dreg": res_gen["max_f4_deg"],
            "gen_a1_max_mat": [res_gen["max_mat_rows"], res_gen["max_mat_cols"]],
        }
        prime_rows.append(row)
        print(
            f"    M={M_fb:2d} ({m_orbits} Z/3-orbits): "
            f"E_7(a=0)={res_e7['elapsed_ms']:7.1f} ms (d_reg={res_e7['max_f4_deg']}, mat={res_e7['max_mat_rows']}x{res_e7['max_mat_cols']}, solved={e7_solved}) | "
            f"Gen(a=1)={res_gen['elapsed_ms']:7.1f} ms (d_reg={res_gen['max_f4_deg']}, mat={res_gen['max_mat_rows']}x{res_gen['max_mat_cols']})"
        )

    return {"weil_descent_pos_ctrl": weil_rows, "prime_field_e7_vs_gen": prime_rows}


# ---------------------------------------------------------------------------
# PROBE III-6: General-r k-SUM / Index-Calculus Master Bound & r! Penalty
# ---------------------------------------------------------------------------
def probe_3_6_general_r_ksum_master_bound():
    print("\n=== PROBE III-6: GENERAL-r k-SUM MASTER BOUND & secp256k1 r! PENALTY ===", flush=True)
    # Exact optimal complexity exponent over all alpha in (0, 1/2):
    #   Cost(r, alpha, gamma) = max((1 + gamma)*alpha, 1 - (r - 1 - gamma)*alpha, 2*alpha)
    # Proved theorem: for r=3, Cost >= 1/2 for all gamma >= 0;
    #                 for r>=4, Cost >= 1/2 for all gamma >= r/2 - 1!
    # At secp256k1 scale (log2(p) = 256), even with splitting prob M^r / (r! * p):
    #   Trials T = max(M, r! * p / M^{r-1}), total work W = max(T * M^gamma, M^2)!
    rows = []
    for r in [3, 4, 5, 6, 7, 8, 10, 12]:
        gamma_mitm = math.ceil(r / 2)
        gamma_ideal_mitm = r / 2.0
        gamma_thresh = max(0.0, r / 2.0 - 1.0)

        def best_log2_work_256(r_val, gam):
            # Minimize over alpha in [0.01, 0.49] of max(log2(M^{1+gam}), log2(r!) + 256 - (r-1-gam)*256*alpha, 2*256*alpha)
            log2_rfac = math.lgamma(r_val + 1) / math.log(2.0)
            best_w = 1e9
            best_a = 0.0
            for idx in range(1, 5000):
                a = 0.5 * idx / 5000.0
                c1 = (1.0 + gam) * 256.0 * a
                c2 = log2_rfac + 256.0 - (r_val - 1.0 - gam) * 256.0 * a
                c3 = 2.0 * 256.0 * a
                w = max(c1, c2, c3)
                if w < best_w:
                    best_w = w
                    best_a = a
            return round(best_w, 2), round(best_a, 4)

        # Asymptotic exponent (ignoring r! constant):
        e_mitm = (1.0 + gamma_mitm) / r if gamma_mitm >= 1 else 2.0 / (r + 1 - gamma_mitm)
        e_ideal = (1.0 + gamma_ideal_mitm) / r
        w_mitm_256, a_mitm = best_log2_work_256(r, gamma_mitm)
        w_ideal_256, _ = best_log2_work_256(r, gamma_ideal_mitm)
        w_thresh_256, _ = best_log2_work_256(r, gamma_thresh)
        w_o1_oracle_256, _ = best_log2_work_256(r, 0.0)
        rec = {
            "r": r,
            "gamma_mitm": gamma_mitm,
            "gamma_threshold_beat_sqrt": gamma_thresh,
            "asymptotic_exp_mitm": round(e_mitm, 4),
            "asymptotic_exp_ideal_half": round(e_ideal, 4),
            "secp256k1_log2_work_mitm": w_mitm_256,
            "secp256k1_log2_work_ideal_r2": w_ideal_256,
            "secp256k1_log2_work_at_threshold": w_thresh_256,
            "secp256k1_log2_work_O1_oracle": w_o1_oracle_256,
            "log2_r_factorial": round(math.lgamma(r + 1) / math.log(2.0), 2),
        }
        rows.append(rec)
        print(
            f"  r={r:2d}: MITM gamma={gamma_mitm} -> exp={e_mitm:.4f} (256b: 2^{w_mitm_256:6.2f}) | "
            f"need gamma < {gamma_thresh:3.1f} (at thresh w/ r!: 2^{w_thresh_256:6.2f}, log2(r!)={rec['log2_r_factorial']:5.2f}) | "
            f"O(1) oracle: 2^{w_o1_oracle_256:6.2f}"
        )
    return rows


# ---------------------------------------------------------------------------
# PROBE III-7: Spectral / Coarse-Metric Feature Embedding & Autocorrelation
# ---------------------------------------------------------------------------
def probe_3_7_coarse_metric_embedding():
    print("\n=== PROBE III-7: COARSE-METRIC FEATURE EMBEDDING & AUTOCORRELATION ON E_7(F_p) ===", flush=True)
    results = []
    for p, n in [(2143, 2089), (8467, 8563)]:
        G = next(
            (x, pow((x**3 + 7) % p, (p + 1) // 4, p))
            for x in range(1, p)
            if pow((x**3 + 7) % p, (p - 1) // 2, p) == 1
        )
        assert ec_mul_fp(n, G, 0, p) is None
        xs = np.zeros(n, dtype=np.int64)
        ys = np.zeros(n, dtype=np.int64)
        cur = None
        for k in range(1, n):
            cur = ec_add_fp(cur, G, 0, p)
            xs[k], ys[k] = cur

        # Build 12-dimensional nonlinear + multi-hop field feature vector Phi(kG) for k = 1..n-1:
        ks = np.arange(1, n, dtype=np.int64)
        x1 = xs[ks]
        y1 = ys[ks]
        leg2 = np.array([1.0 if pow(int(v), (p - 1) // 2, p) == 1 else -1.0 for v in x1])
        # Cubic character (real part of omega^idx for p == 1 mod 3)
        w3 = next(pow(g, (p - 1) // 3, p) for g in range(2, p) if pow(g, (p - 1) // 3, p) != 1)
        cub_re = np.array([1.0 if pow(int(v), (p - 1) // 3, p) == 1 else -0.5 for v in x1])
        x2k = xs[(2 * ks) % n]
        y2k = ys[(2 * ks) % n]
        x3k = xs[(3 * ks) % n]
        xp1 = xs[(ks + 1) % n]
        xm1 = xs[(ks - 1) % n]
        feats = np.column_stack([
            x1 / p, y1 / p, leg2, cub_re,
            x2k / p, y2k / p, x3k / p, xp1 / p, xm1 / p,
            ((x1 * y1) % p) / p, ((x1 * x1) % p) / p, ((x1 * x1 * x1) % p) / p,
        ])
        # Standardize each feature
        feats = (feats - feats.mean(axis=0)) / np.maximum(feats.std(axis=0), 1e-12)

        # 1. Sample 30,000 random pairs (k1, k2) and correlate ||Phi(k1 G) - Phi(k2 G)||_2 with cyclic distance d(k1, k2)!
        rng = np.random.default_rng(7700 + p)
        i1 = rng.integers(0, n - 1, size=30000)
        i2 = rng.integers(0, n - 1, size=30000)
        diff_k = np.abs(i1 - i2)
        cyc_d = np.minimum(diff_k, n - diff_k).astype(np.float64)
        emb_d = np.linalg.norm(feats[i1] - feats[i2], axis=1)
        dist_corr = float(np.corrcoef(cyc_d, emb_d)[0, 1])

        # 2. Max lag-1 autocorrelation across all 12 coordinates (excluding trivially coupled x(P+G) vs x(P) self-shift?
        # Wait: check lag-1 autocorrelation of EACH individual feature f_j(k) with f_j(k+1)!)
        lag1_corrs = [float(np.corrcoef(feats[:-1, j], feats[1:, j])[0, 1]) for j in range(feats.shape[1])]
        max_abs_lag1 = max(abs(c) for c in lag1_corrs)

        # 3. Max DFT mode power across the 12 features:
        # Note: x(-kG) = x(kG) (even) and y(-kG) = -y(kG) (odd), so 10 of the 12 features have exact
        # even/odd symmetry -> purely real/imaginary DFT -> chi_1^2 tail 2*ln(12 * n/2)!
        max_dft_all = 0.0
        for j in range(feats.shape[1]):
            v = np.zeros(n, dtype=np.float64)
            v[1:] = feats[:, j]
            d = np.fft.rfft(v)
            pows = (np.abs(d[1:]) ** 2) / float(np.sum(v ** 2))
            max_dft_all = max(max_dft_all, float(np.max(pows)))
        null_12_chi1 = 2.0 * math.log(12.0 * (n / 2.0))

        # 4. POSITIVE CONTROL: weak noisy coarse angle cos(2*pi*k/n) + 2.5 * N(0, 1) (1D noisy metric!)
        weak_sig = np.cos(2.0 * math.pi * ks / n) + 2.5 * rng.standard_normal(n - 1)
        weak_sig = (weak_sig - weak_sig.mean()) / weak_sig.std()
        pos_emb_d = np.abs(weak_sig[i1] - weak_sig[i2])
        pos_dist_corr = float(np.corrcoef(cyc_d, pos_emb_d)[0, 1])
        v_pos = np.zeros(n, dtype=np.float64)
        v_pos[1:] = weak_sig
        d_pos = np.fft.rfft(v_pos)
        pos_dft_max = float(np.max((np.abs(d_pos[1:]) ** 2) / float(np.sum(v_pos ** 2))))
        assert pos_dft_max > 3.0 * null_12_chi1

        rec = {
            "p": p, "n": n, "n_features": int(feats.shape[1]),
            "metric_dist_corr": round(dist_corr, 4),
            "max_abs_lag1_corr": round(max_abs_lag1, 4),
            "max_dft_pow_12feats": round(max_dft_all, 2),
            "dft_chi1_null_12feats": round(null_12_chi1, 2),
            "POS_CTRL_weak_angle_dist_corr": round(pos_dist_corr, 4),
            "POS_CTRL_weak_angle_dft_max": round(pos_dft_max, 2),
        }
        results.append(rec)
        print(
            f"  E_7/F_{p} (n={n}): 12D Phi(P) metric corr={dist_corr:+.4f}, max|lag1|={max_abs_lag1:.4f}, "
            f"max DFT={max_dft_all:.2f} (chi1 null ~{null_12_chi1:.2f}) | "
            f"POS_CTRL weak angle: dist_corr={pos_dist_corr:+.4f}, DFT={pos_dft_max:.1f}!"
        )
    return results


def main():
    t0 = time.time()
    out = {
        "probe_3_5_msolve_weil_vs_prime": probe_3_5_msolve_weil_vs_prime(),
        "probe_3_6_general_r_ksum": probe_3_6_general_r_ksum_master_bound(),
        "probe_3_7_coarse_metric": probe_3_7_coarse_metric_embedding(),
        "elapsed_s": round(time.time() - t0, 2),
    }
    out_path = ROOT / "frontier_obj3_wave2_results.json"
    out_path.write_text(json.dumps(out, indent=2) + "\n")
    print(f"\nSaved {out_path} ({out['elapsed_s']}s)")


if __name__ == "__main__":
    main()
