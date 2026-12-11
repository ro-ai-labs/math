"""Self-contained n^{2/3 + o(1)} mod-p^2 sublinear evaluator & blind signed-k recovery
for M_k = F_{y/x}(k) and M_k^* = F_{x/y}(k) on E_7: y^2 = x^3 + 7.

Implements BOTH:
  - Blocked FLINT rational/Strassen bivariate-composition evaluator over Z/p^2 Z
  - Balanced rational tree + Kedlaya-Umans multimodular CRT grid over Z/p^2 Z
  - Exact nearest-Eisenstein lattice recovery of signed k in {1..n-1} from mod p^2 alone
"""
from __future__ import annotations

from itertools import product
from math import isqrt, prod
import time

import flint
import numpy as np
import sympy as sp

from .arithmetic import (
    canonical_lift_point,
    ec_add_proj_mod_M,
    ec_mul_proj_mod_M,
    find_pi_for_e7,
)


def verify_degree3_mixed_identities_sympy() -> bool:
    """Symbolic verification of separated degree-3 rational addition identities for y/x and x/y."""
    X, Y, u, v = sp.symbols("X Y u v")
    lam = (Y - v) / (X - u)
    x3 = lam**2 - X - u
    y3 = lam * (X - x3) - Y
    C0 = v * (u * X**3 - 42 * X - 14 * u)
    C1 = (14 - u**3) * X + 42 * u
    Df = (X - u) * (u**2 * X**2 - 28 * X - 28 * u)
    Dinv = (u**3 + 7) * X**3 + 63 * u * X**2 + 63 * u**2 * X + (7 * u**3 - 392)

    def zero_on_curve(expr) -> bool:
        num = sp.expand(sp.together(expr).as_numer_denom()[0])
        _, r1 = sp.div(num, Y**2 - X**3 - 7, Y)
        _, r2 = sp.div(sp.expand(r1), v**2 - u**3 - 7, v)
        return sp.expand(r2) == 0

    assert zero_on_curve(y3 / x3 - (C0 + Y * C1) / Df)
    assert zero_on_curve(x3 / y3 - (C0 - Y * C1) / Dinv)
    assert zero_on_curve((C0 + Y * C1) * (C0 - Y * C1) - Df * Dinv)
    return True


def _matadd(A, B, sign: int = 1):
    return [[x + sign * y for x, y in zip(ra, rb)] for ra, rb in zip(A, B)]


def _square_product(A, B):
    size = len(A)
    if size <= 2:
        return [
            [sum(A[i][k] * B[k][j] for k in range(size)) for j in range(size)]
            for i in range(size)
        ]
    mid = size // 2

    def quarters(M):
        return [[row[c : c + mid] for row in M[r : r + mid]] for r in (0, mid) for c in (0, mid)]

    a, b, c, d = quarters(A)
    e, f, g, h = quarters(B)
    m1 = _square_product(_matadd(a, d), _matadd(e, h))
    m2 = _square_product(_matadd(c, d), e)
    m3 = _square_product(a, _matadd(f, h, -1))
    m4 = _square_product(d, _matadd(g, e, -1))
    m5 = _square_product(_matadd(a, b), h)
    m6 = _square_product(_matadd(c, a, -1), _matadd(e, f))
    m7 = _square_product(_matadd(b, d, -1), _matadd(g, h))
    tl = _matadd(_matadd(_matadd(m1, m4), m5, -1), m7)
    br = _matadd(_matadd(_matadd(m1, m2, -1), m3), m6)
    return [x + y for x, y in zip(tl, _matadd(m3, m5))] + [
        x + y for x, y in zip(_matadd(m2, m4), br)
    ]


def _rect_product(A, B):
    rows, inner, cols = len(A), len(B), len(B[0])
    size = 1 << (min(rows, inner, cols) - 1).bit_length()
    out = [[0 for _ in range(cols)] for _ in range(rows)]

    def tile(M, r, c):
        return [
            [M[i][j] if i < len(M) and j < len(M[0]) else 0 for j in range(c, c + size)]
            for i in range(r, r + size)
        ]

    for r in range(0, rows, size):
        for c in range(0, cols, size):
            for k in range(0, inner, size):
                tp = _square_product(tile(A, r, k), tile(B, k, c))
                for i in range(min(size, rows - r)):
                    for j in range(min(size, cols - c)):
                        out[r + i][c + j] += tp[i][j]
    return out


def _product_layers(polys):
    layers = [polys]
    while len(polys) > 1:
        polys = [prod(polys[i : i + 2]) for i in range(0, len(polys), 2)]
        layers.append(polys)
    return layers


def _interpolate(ctx, nodes, values):
    tree = _product_layers([ctx.gen() - z for z in nodes])
    h = tree[-1][0]
    denoms = h.derivative().multipoint_evaluate(nodes)
    level = [ctx([v / d]) for v, d in zip(values, denoms)]
    for factors in tree[:-1]:
        level = [
            level[i] * factors[i + 1] + level[i + 1] * factors[i] if i + 1 < len(level) else level[i]
            for i in range(0, len(level), 2)
        ]
    return h, level[0]


def _compose_bivariate(coeffs, subst, h):
    ctx = h.context()
    pc = isqrt(len(coeffs)) or 1
    width = max(p.degree() for p in coeffs) + 1
    if width == 0:
        return ctx.zero()
    powers = [ctx.one()]
    for _ in range(pc):
        powers.append((powers[-1] * subst) % h)
    chunks = [
        [ctx([p[i] for i in range(pos, min(pos + width, h.degree()))]) for pos in range(0, h.degree(), width)]
        for p in powers[:-1]
    ]
    groups = [coeffs[i : i + pc] for i in range(0, len(coeffs), pc)]
    groups[-1] += [ctx.zero()] * (pc - len(groups[-1]))
    prods = _rect_product(groups, chunks)
    res = ctx.zero()
    for row in reversed(prods):
        exp_c = [0] * ((len(row) + 1) * width)
        for blk, poly in enumerate(row):
            for off, val in enumerate(poly.coeffs()):
                exp_c[blk * width + off] += val
        res = (res * powers[-1] + ctx(exp_c)) % h
    return res


def _affine(P, M: int) -> tuple[int, int]:
    invZ = pow(P[2], -1, M)
    return ((P[0] * invZ) % M, (P[1] * invZ) % M)


def _multiples(P, count: int, M: int):
    Q = (0, 1, 0)
    for _ in range(count):
        Q = ec_add_proj_mod_M(Q, P, 0, 7, M)
        yield _affine(Q, M)


def _baby_factors_mixed(ctx, baby_g, baby_r, mode: str = "M"):
    X = ctx.gen()

    def factor_y_over_x(pts):
        out = [(X, (ctx.zero(), ctx.one()))]
        for u, v in pts:
            c0 = v * (u * X**3 - 42 * X - 14 * u)
            c1 = (14 - u**3) * X + 42 * u
            den = (X - u) * (u * u * X**2 - 28 * X - 28 * u)
            out.append((den, (c0, c1)))
        return out

    def factor_x_over_y(pts):
        out = [(X**3 + 7, (ctx.zero(), X))]
        for u, v in pts:
            c0 = v * (u * X**3 - 42 * X - 14 * u)
            c1 = -((14 - u**3) * X + 42 * u)
            den = (u**3 + 7) * X**3 + 63 * u * X**2 + 63 * u * u * X + (7 * u**3 - 392)
            out.append((den, (c0, c1)))
        return out

    return (
        (factor_x_over_y(baby_g), factor_y_over_x(baby_r))
        if mode == "M"
        else (factor_y_over_x(baby_g), factor_x_over_y(baby_r))
    )


def _clear_denominators(factors):
    den = _product_layers([d for d, _ in factors])[-1][0]
    terms = [[(den // d) * num for num in nums] for d, nums in factors]
    return den, terms


def blocked_mixed_trace_mod_p2(G, R, n: int, p: int, mode: str = "M") -> tuple[int, int, int]:
    """Sublinear blocked evaluation of M_k (or M_k^*) mod p^2 from lifted G, R alone."""
    M = p * p
    ctx = flint.fmpz_mod_poly_ctx(M)
    count = (n - 1) // 2
    width = 1
    while (width + 1) ** 3 <= count:
        width += 1
    giants = (count + 1) // width - 1

    baby_g = list(_multiples(G, width - 1, M))
    baby_r = list(_multiples(R, width - 1, M))

    def eval_term(A, B):
        if mode == "M":
            return (B[1] * A[0] * pow(B[0] * A[1], -1, M)) % M
        return (B[0] * A[1] * pow(B[1] * A[0], -1, M)) % M

    partial = sum(eval_term(A, B) for A, B in zip(baby_g, baby_r)) % M
    for m in range((giants + 1) * width, count + 1):
        A = _affine(ec_mul_proj_mod_M(m, G, 0, 7, M), M)
        B = _affine(ec_mul_proj_mod_M(m, R, 0, 7, M), M)
        partial = (partial + eval_term(A, B)) % M

    gstep = ec_mul_proj_mod_M(width, G, 0, 7, M)
    rstep = ec_mul_proj_mod_M(width, R, 0, 7, M)
    gx, gy = map(list, zip(*_multiples(gstep, giants, M)))
    rx, ry = map(list, zip(*_multiples(rstep, giants, M)))

    h, subst = _interpolate(ctx, gx, rx)
    left, right = _baby_factors_mixed(ctx, baby_g, baby_r, mode=mode)
    den_g, terms_g = _clear_denominators(left)
    den_r, terms_r = _clear_denominators(right)
    den_g_vals = den_g.multipoint_evaluate(gx)
    den_r_vals = den_r.multipoint_evaluate(rx)

    full = [0] * giants
    for eta in range(2):
        for eps in range(2):
            lpolys = [pair[eta] for pair in terms_g]
            rpolys = [pair[eps] for pair in terms_r]
            lsize = max(poly.degree() for poly in lpolys) + 1
            rsize = max(poly.degree() for poly in rpolys) + 1
            if min(lsize, rsize) == 0:
                continue
            A_mat = [[poly[j] for poly in rpolys] for j in range(rsize)]
            B_mat = [[poly[i] for i in range(lsize)] for poly in lpolys]
            coeffs = [ctx(row) for row in _rect_product(A_mat, B_mat)]
            poly_comp = _compose_bivariate(coeffs, subst, h)
            for j, val in enumerate(poly_comp.multipoint_evaluate(gx)):
                full[j] = (full[j] + int(val) * pow(gy[j], eta, M) * pow(ry[j], eps, M)) % M

    subtotal = sum(v * pow(int(d) * int(e), -1, M) for v, d, e in zip(full, den_g_vals, den_r_vals)) % M
    return (partial + subtotal) % M, width, giants


def recover_signed_k_from_mod_p2(
    trace_mod_p2: int, p: int, n: int, pi_coords: tuple[int, int], mode: str = "M"
) -> tuple[int, tuple[int, int]]:
    """Recover exact signed k in {1..n-1} blindly from a single scalar M_k or M_k^* mod p^2."""
    M = p * p
    u_pi, w_pi = pi_coords
    om_p = (-u_pi * pow(w_pi, -1, p)) % p
    om_p2 = (om_p - (om_p * om_p + om_p + 1) * pow(2 * om_p + 1, -1, M)) % M
    pu = u_pi * u_pi - w_pi * w_pi
    pw = 2 * u_pi * w_pi - w_pi * w_pi
    assert (pu + pw * om_p2) % M == 0

    t3 = (trace_mod_p2 * pow(3, -1, M)) % M
    q0_b = (t3 * (pu - pw)) // M
    q1_b = (-t3 * pw) // M
    best = None
    for dq0 in (-1, 0, 1, 2):
        for dq1 in (-1, 0, 1, 2):
            q0, q1 = q0_b + dq0, q1_b + dq1
            a = t3 - (q0 * pu - q1 * pw)
            b = -(q0 * pw + q1 * pu - q1 * pw)
            norm_ab = a * a - a * b + b * b
            if best is None or norm_ab < best[0]:
                best = (norm_ab, (3 * a, 3 * b))

    c0, c1 = best[1]
    assert (c0 + c1 * om_p2) % M == trace_mod_p2
    ua, wa = u_pi - 1, w_pi
    om_n = (-ua * pow(wa, -1, n)) % n
    val_a = (c0 + c1 * om_n) % n
    if mode == "M":
        k_rec = (-pow((2 * val_a) % n, -1, n)) % n
    else:
        k_rec = (-2 * val_a) % n
    return int(k_rec), (int(c0), int(c1))


def _rational_tree(left, right, stride: int):
    layer = []
    for (dx, lx), (dz, rz) in zip(left, right):
        dz_enc = dz.inflate(stride)
        nums = [a * b.inflate(stride) for a, b in product(lx, rz)]
        layer.append((dx, dz_enc, nums))
    while len(layer) > 1:
        merged = []
        for i in range(0, len(layer) - 1, 2):
            dx, dz, ns = layer[i]
            ex, ez, ms = layer[i + 1]
            merged.append((dx * ex, dz * ez, [a * (ex * ez) + b * (dx * dz) for a, b in zip(ns, ms)]))
        if len(layer) % 2:
            merged.append(layer[-1])
        layer = merged
    dx, dz, nums = layer[0]
    return dx, dz.deflate(stride), nums


def _multidigits(e: int, radix: int, m: int) -> tuple[int, ...]:
    digs = []
    for _ in range(m):
        e, r = divmod(e, radix)
        digs.append(r)
    assert e == 0
    return tuple(digs)


def _prime_grid_values(tensor, targets, q: int, cap: int):
    d = tensor.shape[0]
    arity = len(tensor.shape)
    powers = np.array([[pow(z, i, q) for i in range(d)] for z in range(q)], dtype=np.int64)
    vals = tensor % q
    if max(q, d) ** arity <= cap:
        for axis in range(arity):
            vals = np.moveaxis(np.tensordot(powers, vals, axes=(1, axis)), 0, axis) % q
        return [int(vals[tuple(z % q for z in node)]) for node in targets], True
    out = []
    for node in targets:
        v = vals
        for z in node:
            v = np.tensordot(powers[z % q], v, axes=(0, 0)) % q
        out.append(int(v))
    return out, False


def _crt_evaluate(poly, stride: int, nodes, modulus: int, m: int, cap: int):
    radix = 1
    while radix**m < stride:
        radix += 1
    tensor = np.zeros((radix,) * (2 * m), dtype=np.int64)
    terms = []
    for pos, coeff in enumerate(poly.coeffs()):
        if not coeff:
            continue
        j, i = divmod(pos, stride)
        addr = _multidigits(i, radix, m) + _multidigits(j, radix, m)
        terms.append((addr, int(coeff)))
        tensor[addr] = int(coeff)
    nodes_exp = [tuple(pow(c, radix**j, modulus) for c in node for j in range(m)) for node in nodes]
    bound = max(1, len(terms)) * modulus ** (1 + 2 * m * (radix - 1))
    residues = [0] * len(nodes)
    combined, q = 1, 1
    while combined <= bound:
        q = int(sp.nextprime(q))
        vals, _ = _prime_grid_values(tensor, nodes_exp, q, cap)
        inv = pow(combined, -1, q)
        residues = [r + combined * (((v - r) * inv) % q) for r, v in zip(residues, vals)]
        combined *= q
    for r, node in zip(residues, nodes_exp):
        exact = sum(c * prod(z**e for z, e in zip(node, exps)) for exps, c in terms)
        assert r == exact and r < combined
    return [r % modulus for r in residues], dict(radix=radix, crt_bits=combined.bit_length())


def crt_grid_evaluate_mixed_mod_p2(
    p: int, n: int, base: tuple[int, int], k: int, m: int, width: int, cap: int, mode: str = "M"
) -> dict:
    """Balanced rational tree + Kedlaya-Umans multimodular CRT grid over Z/p^2 Z + blind recovery."""
    M = p * p
    ctx = flint.fmpz_mod_poly_ctx(M)
    G = canonical_lift_point(base[0], base[1], 0, 7, p, n, 2)
    R = ec_mul_proj_mod_M(k, G, 0, 7, M)
    count = (n - 1) // 2
    giants = (count + 1) // width - 1
    left, right = _baby_factors_mixed(
        ctx, list(_multiples(G, width - 1, M)), list(_multiples(R, width - 1, M)), mode=mode
    )
    stride = 3 * width + 2
    dx, dz, nums = _rational_tree(left, right, stride)
    giant_g = list(_multiples(ec_mul_proj_mod_M(width, G, 0, 7, M), giants, M))
    giant_r = list(_multiples(ec_mul_proj_mod_M(width, R, 0, 7, M), giants, M))
    nodes = [(a[0], b[0]) for a, b in zip(giant_g, giant_r)]
    totals = [0] * len(nodes)
    max_bits = 0
    for (eta, eps), num in zip(product(range(2), repeat=2), nums):
        vals, st = _crt_evaluate(num, stride, nodes, M, m, cap)
        max_bits = max(max_bits, st["crt_bits"])
        for j, v in enumerate(vals):
            totals[j] = (totals[j] + v * pow(giant_g[j][1], eta, M) * pow(giant_r[j][1], eps, M)) % M
    subtotal = sum(v * pow(int(dx(x) * dz(z)), -1, M) for v, (x, z) in zip(totals, nodes)) % M
    g_pts = list(_multiples(G, count, M))
    r_pts = list(_multiples(R, count, M))
    direct = (
        [(B[1] * A[0] * pow(B[0] * A[1], -1, M)) % M for A, B in zip(g_pts, r_pts)]
        if mode == "M"
        else [(B[0] * A[1] * pow(B[1] * A[0], -1, M)) % M for A, B in zip(g_pts, r_pts)]
    )
    trace = (sum(direct[: width - 1]) + subtotal + sum(direct[(giants + 1) * width - 1 :])) % M
    assert trace == sum(direct) % M
    pi_coords = find_pi_for_e7(p, n, base)
    k_rec, _ = recover_signed_k_from_mod_p2(trace, p, n, pi_coords, mode=mode)
    assert k_rec == k
    return dict(
        p=p, n=n, k=k, mode=mode, digits=m, blocks_verified=giants, max_crt_bits=max_bits, blind_k=k_rec
    )


def run_sublinear_blind_benchmark(full: bool = False, verbose: bool = True) -> dict:
    """Run blocked Strassen + Kedlaya-Umans CRT blind signed-k recovery over Z/p^2 Z."""
    t0 = time.perf_counter()
    verify_degree3_mixed_identities_sympy()
    curves = (
        [(43, 31, (2, 12)), (67, 79, (2, 22)), (79, 67, (1, 18)), (163, 139, (2, 34)), (211, 199, (3, 33)), (823, 829, None), (8467, 8563, None)]
        if full
        else [(43, 31, (2, 12)), (67, 79, (2, 22)), (211, 199, (3, 33))]
    )
    total_ok = 0
    curve_rows = []
    for p, n, base in curves:
        if base is None:
            base = next(
                (x, pow(y2, (p + 1) // 4, p))
                for x in range(1, p)
                if pow(y2 := (x**3 + 7) % p, (p - 1) // 2, p) == 1
            )
        pi_coords = find_pi_for_e7(p, n, base)
        M = p * p
        G = canonical_lift_point(base[0], base[1], 0, 7, p, n, 2)
        ks = list(range(1, n)) if (full and n < 200) else [1, 2, 3, 5, (n + 1) // 2, n - 2, n - 1]
        for k in ks:
            R = ec_mul_proj_mod_M(k, G, 0, 7, M)
            for mode in ("M", "Mstar"):
                tr, w, jg = blocked_mixed_trace_mod_p2(G, R, n, p, mode=mode)
                k_rec, _ = recover_signed_k_from_mod_p2(tr, p, n, pi_coords, mode=mode)
                assert k_rec == k
                total_ok += 1
        curve_rows.append(dict(p=p, n=n, width=w, giants=jg, blind_recoveries=2 * len(ks)))
        if verbose:
            print(f"  p={p:4d} n={n:4d} (B={w:2d}, J={jg:3d}): {2*len(ks)}/{2*len(ks)} blind signed recoveries OK")

    crt_cases = [(43, 31, (2, 12), 2), (211, 199, (3, 33), 4)] if full else [(43, 31, (2, 12), 2)]
    crt_rows = []
    for p, n, base, width in crt_cases:
        for k in (1, 3):
            for m in (1, 2):
                res = crt_grid_evaluate_mixed_mod_p2(p, n, base, k, m, width, 262144 if m == 1 else 65536)
                crt_rows.append(res)
                if verbose:
                    print(f"  CRT p={p:3d} n={n:3d} k={k} m={m}: blocks={res['blocks_verified']} OK | crt_bits={res['max_crt_bits']} | blind_k={res['blind_k']}")

    return dict(
        total_blind_recoveries=total_ok,
        blocked=curve_rows,
        crt=crt_rows,
        elapsed_s=round(time.perf_counter() - t0, 3),
    )
