#!/usr/bin/env python3
"""Exact zero-float certificate generator for Paper 20:
Maxima and Limiting Laws for Gaussian Elliptic Reciprocity Symbols.

Pure standard-library Python 3 (zero third-party dependencies, zero floating-point
arithmetic, zero `assert` statements — every invariant is enforced via `require()`
so verification remains active under `python3 -BO`).

Certifies:
1. Full 384-state SL_2(Z[i]/(2+2i)) Sczech cocycle tables reconstructed directly from
   Paper 07's E_{-4}[2(1+i)] generator tables (`WP4`, `Z2`, `F24`, `FAC4`, `ST11`),
   including exact real-valuedness, 32-divisibility (1/4-integrality of W_g),
   48-column slope dependence, odd-odd vanishing of L_g, D_u vanishing, and the
   8-element left symmetry group collapsing 384 states into 48 orbits.
2. Exact normalized remainder base-case bound |F_g(P)| <= 3|c|/4 across all
   296,448 triples (g, a, c) with g in SL_2(Z[i]/(2+2i)), 1 <= N(c) <= 20,
   gcd(a, c) = 1, and 2*N(a) <= N(c), plus exact sharp norm-by-norm maxima
   (in particular 1/4 at N=1, 3/4 at N=2, 3/2 at N=4, 6/5 at N=5).
3. Exact cross-verification of all 12 closed forms K_+(n^{-1}, c) for
   n in {+-1, +-i, +-1+-i, +-2, +-2i} on all 391 primary moduli 5 <= N(c) <= 1000.
4. Exhaustive finite census across ALL 1,655 primary Gaussian moduli and ALL
   3,094,160 coprime residue classes in 5 <= N(c) < 4225 (|c| < 65), including the
   sub-benchmark 5 <= N(c) < 2401 (939 moduli, 999,128 classes), certifying:
   - zero violations of |K_+(k, c)| <= M(c),
   - exact attainment max_k |K_+(k, c)| = M(c) on every modulus,
   - complete catalog of the EXACTLY 13 sporadic moduli (all with N(c) <= 289)
     having any maximizer outside S_5 = {-1, i, -i, (2i)^{-1}, (-2i)^{-1}},
   - exact match against the 5-regime analytical maximizer-set classification
     across all 1,541 primary moduli in 289 < N(c) < 4225,
   - the uniform remainder, its signed equality classes and the tail maxima,
   - exact second-tier spectral gap statistics max_{k not in S_5} |K_+(k, c)| / M(c).
"""

import hashlib
import json
import os
import re
from collections import Counter, defaultdict
from fractions import Fraction
from math import gcd, isqrt
from pathlib import Path


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"CERTIFICATION FAILURE: {msg}")


# ---------------------------------------------------------------------------
# Exact Gaussian integer arithmetic matching Paper7.GaussianTables
# ---------------------------------------------------------------------------

def gadd(a, b):
    return (a[0] + b[0], a[1] + b[1])


def gsub(a, b):
    return (a[0] - b[0], a[1] - b[1])


def gneg(a):
    return (-a[0], -a[1])


def gconj(a):
    return (a[0], -a[1])


def gmul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def gnorm(a):
    return a[0] * a[0] + a[1] * a[1]


def divmod_nearest(a, b):
    nb = gnorm(b)
    require(nb > 0, "divmod_nearest by zero")
    num = gmul(a, gconj(b))
    qr = (2 * num[0] + nb) // (2 * nb)
    qi = (2 * num[1] + nb) // (2 * nb)
    q = (qr, qi)
    return q, gsub(a, gmul(q, b))


def egcd_g(a, b):
    x0, y0 = (1, 0), (0, 0)
    x1, y1 = (0, 0), (1, 0)
    while b != (0, 0):
        q, r = divmod_nearest(a, b)
        a, b = b, r
        x0, x1 = x1, gsub(x0, gmul(q, x1))
        y0, y1 = y1, gsub(y0, gmul(q, y1))
    return a, x0, y0


def complete_col(a, c):
    g, x, y = egcd_g(a, c)
    require(gnorm(g) == 1, f"column ({a}, {c}) not coprime (gcd={g})")
    ginv = gconj(g)
    d = gmul(x, ginv)
    b = gneg(gmul(y, ginv))
    require(gsub(gmul(a, d), gmul(b, c)) == (1, 0), "determinant != 1")
    return a, b, c, d


# Pure Fin 8 ring Z[i]/(2+2i) matching Paper7.GaussianTables
NEG8 = (0, 3, 2, 1, 6, 5, 4, 7)
REP8 = ((0, 0), (1, 0), (2, 0), (-1, 0), (0, 1), (1, 1), (0, -1), (-1, 1))
REP8_R = tuple(p[0] for p in REP8)
REP8_I = tuple(p[1] for p in REP8)


def idx8_mod4(u0: int, v0: int) -> int:
    if v0 >= 2:
        u = (u0 + 2) % 4
        v = v0 - 2
    else:
        u = u0
        v = v0
    return (4 * v + u) % 8


IDX8_TAB = tuple(
    tuple(idx8_mod4(u0, v0) for v0 in range(4))
    for u0 in range(4)
)


def idx8(z) -> int:
    return IDX8_TAB[z[0] & 3][z[1] & 3]


ADD8 = tuple(
    tuple(idx8_mod4((x % 4 + y % 4) % 4, (x // 4 + y // 4) % 4) for y in range(8))
    for x in range(8)
)
MUL8 = tuple(
    tuple(
        idx8_mod4(
            ((x % 4) * (y % 4) + 4 - ((x // 4) * (y // 4)) % 4) % 4,
            ((x % 4) * (y // 4) + (x // 4) * (y % 4)) % 4,
        )
        for y in range(8)
    )
    for x in range(8)
)

# Paper 07 E_{-4}[2(1+i)] exact tables (unconditionally authenticated against Paper7/*.lean)
WP4 = ((0, 0), (0, 4), (0, 0), (0, 4), (0, -4), (4, 0), (0, -4), (-4, 0))
Z2 = ((0, 0), (1, 1), (0, 0), (-1, -1), (1, -1), (0, 0), (-1, 1), (0, 0))
F24 = ((0, 0), (0, -1), (0, 0), (0, -1), (0, 1), (-2, 0), (0, 1), (2, 0))
FAC4 = ((2, 0), (-1, -1), (-1, 1))

ST11 = (
    (0, 2, 2, -4), (0, 2, 3, 2), (0, 2, 1, 2),
    (0, 3, 2, 2),  (0, 3, 3, -1), (0, 3, 1, -1),
    (0, 1, 2, 2),  (0, 1, 3, -1), (0, 1, 1, -1),
    (1, 5, 5, -4), (1, 5, 6, 2), (1, 5, 4, 2),
    (1, 6, 5, 2),  (1, 6, 6, -1), (1, 6, 4, -1),
    (1, 4, 5, 2),  (1, 4, 6, -1), (1, 4, 4, -1),
    (2, 7, 7, -4), (2, 7, 4, 2), (2, 7, 6, 2),
    (2, 4, 7, 2),  (2, 4, 4, -1), (2, 4, 6, -1),
    (2, 6, 7, 2),  (2, 6, 4, -1), (2, 6, 6, -1),
)


EXPECTED_PAPER07_GAUSSIAN_TABLES_SHA256 = (
    "7ff43cad6f74867867dd27991d00098a78184113c4c9295559900b66b566b845"
)
EXPECTED_PAPER07_GAUSSIAN_EXTREMALITY_SHA256 = (
    "861c0171c674c74e6289cfe47a219a6bc46803f25527538bf19e4cdad51eb451"
)


def strip_lean_comments(text: str, filename: str) -> str:
    """Restricted-format lexical Lean 4 comment stripper and string/char masker respecting
    line-comment (`--`) precedence, arbitrarily nested block comments (`/- ... -/`),
    character literals (`'c'`, `'\\x'`), and string literals (`"..."`)."""
    out = []
    n = len(text)
    i = 0
    depth = 0
    in_str = False
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
        elif in_str:
            if ch == "\\" and i + 1 < n:
                if nxt == "\n":
                    out.append("\n")
                else:
                    out.append(" ")
                i += 2
            elif ch == '"':
                in_str = False
                out.append(ch)
                i += 1
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
        else:
            if ch == "-" and nxt == "-":
                i += 2
                while i < n and text[i] != "\n":
                    i += 1
            elif ch == "/" and nxt == "-":
                depth = 1
                out.append(" ")
                i += 2
            elif ch == "-" and nxt == "/":
                require(False, f"Stray closing block-comment delimiter '-/' in {filename}")
            elif ch == "'" and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] in "_'")):
                # Mask Lean character literal ('c' or '\x') so `'"'` never opens a string.
                if nxt == "\\" and i + 3 < n and text[i + 3] == "'":
                    out.append("    ")
                    i += 4
                elif i + 2 < n and text[i + 2] == "'" and nxt != "\n":
                    out.append("   ")
                    i += 3
                else:
                    out.append(ch)
                    i += 1
            elif ch == '"':
                in_str = True
                out.append(ch)
                i += 1
            else:
                out.append(ch)
                i += 1
    require(depth == 0, f"Unclosed block comment in {filename}")
    require(not in_str, f"Unclosed string literal in {filename}")
    return "".join(out)


def read_lean_source_strict(path: Path, filename: str, expected_sha256: str) -> str:
    """Authenticate exact raw bytes of an upstream Paper 07 Lean source file by SHA-256,
    reject any isolated carriage return, and run the restricted-format lexical stripper."""
    raw_bytes = path.read_bytes()
    actual_sha = hashlib.sha256(raw_bytes).hexdigest()
    require(
        actual_sha == expected_sha256,
        f"SHA-256 mismatch for upstream Paper 07 file {filename}: got {actual_sha}, expected {expected_sha256}",
    )
    raw = raw_bytes.decode("utf-8")
    norm = raw.replace("\r\n", "\n")
    require("\r" not in norm, f"Isolated carriage return in {filename}")
    return strip_lean_comments(norm, filename)


def cross_check_paper07_tables(paper07_lean_dir: Path) -> bool:
    """Verify embedded WP4, Z2, F24, FAC4, ST11 against Paper 07 Lean sources.
    Primary authentication pins the exact raw-byte SHA-256 digests of both upstream Paper 07
    Lean files; a secondary restricted-format lexical parser then extracts and cross-checks
    all five table declarations verbatim (with independent pure-kernel `by decide` proofs
    also enforced in `lean/scripts/Audit.lean`)."""
    gt_path = paper07_lean_dir.joinpath("Paper7", "GaussianTables.lean")
    ge_path = paper07_lean_dir.joinpath("Paper7", "GaussianExtremality.lean")
    require(
        gt_path.is_file() and ge_path.is_file(),
        f"Missing required upstream Paper 07 Lean sources under {paper07_lean_dir}",
    )
    gt_txt = read_lean_source_strict(
        gt_path, "GaussianTables.lean", EXPECTED_PAPER07_GAUSSIAN_TABLES_SHA256
    )
    ge_txt = read_lean_source_strict(
        ge_path, "GaussianExtremality.lean", EXPECTED_PAPER07_GAUSSIAN_EXTREMALITY_SHA256
    )

    top_decl_kw = (
        r"(?:@\[|def |private |protected |noncomputable |theorem |lemma |"
        r"structure |inductive |abbrev |instance |section |namespace |end |"
        r"set_option |open |attribute |#)"
    )

    def extract_decl_body(stripped_text: str, name: str, filename: str) -> str:
        # Reject guillemet-escaped occurrences, qualified redefinitions, and duplicate defs.
        require(f"«{name}»" not in stripped_text, f"Guillemet-escaped {name} in {filename}")
        all_defs = re.findall(rf"\b(?:def|abbrev)\s+(?:[A-Za-z0-9_.]+\.)?{re.escape(name)}\b", stripped_text)
        require(len(all_defs) == 1, f"Expected unique def {name} in {filename}, found {len(all_defs)}")
        m = re.search(rf"^def {re.escape(name)}\b", stripped_text, re.M)
        require(m is not None, f"Could not find top-level def {name} in {filename}")
        rest = stripped_text[m.start():]
        m_next = re.search(rf"\n{top_decl_kw}", rest[1:])
        return rest if m_next is None else rest[:m_next.start() + 1]

    def parse_fin_gint_def(stripped_text: str, name: str, n: int):
        cleaned = extract_decl_body(stripped_text, name, "GaussianTables.lean")
        branch_re = r"\|\s*⟨(\d+),\s*_⟩\s*=>\s*\((-?\d+),\s*(-?\d+)\)"
        require(
            re.fullmatch(
                rf"def {re.escape(name)}\s*:\s*Fin {n}\s*→\s*GInt(?:\s*{branch_re})+\s*",
                cleaned,
            ) is not None,
            f"Malformed or unparsed tokens inside {name} in GaussianTables.lean",
        )
        pairs = re.findall(branch_re, cleaned)
        require(len(pairs) == n, f"Expected {n} branches in {name}, got {len(pairs)}")
        out = [None] * n
        for idx_s, a_s, b_s in pairs:
            idx_i = int(idx_s)
            require(0 <= idx_i < n and out[idx_i] is None, f"Duplicate or out-of-range index {idx_i} in {name}")
            out[idx_i] = (int(a_s), int(b_s))
        return tuple(out)

    require(parse_fin_gint_def(gt_txt, "wp4Tab", 8) == WP4, "wp4Tab mismatch vs Paper 07")
    require(parse_fin_gint_def(gt_txt, "z2Tab", 8) == Z2, "z2Tab mismatch vs Paper 07")
    require(parse_fin_gint_def(gt_txt, "f24Tab", 8) == F24, "f24Tab mismatch vs Paper 07")
    require(parse_fin_gint_def(gt_txt, "facDiv4", 3) == FAC4, "facDiv4 mismatch vs Paper 07")

    st_cleaned = extract_decl_body(ge_txt, "st11", "GaussianExtremality.lean")
    entry_re = r"\(\s*⟨(\d+),\s*by decide⟩,\s*⟨(\d+),\s*by decide⟩,\s*⟨(\d+),\s*by decide⟩,\s*(-?\d+)\s*\)"
    require(
        re.fullmatch(
            rf"def st11\s*:\s*List \(Fin 3 × Fin 8 × Fin 8 × ℤ\)\s*:=\s*\[\s*{entry_re}(?:\s*,\s*{entry_re})*\s*\]\s*",
            st_cleaned,
        ) is not None,
        "Malformed or unparsed tokens inside st11 definition in GaussianExtremality.lean",
    )
    st_entries = re.findall(entry_re, st_cleaned)
    parsed_st11 = tuple((int(j), int(u), int(v), int(w)) for j, u, v, w in st_entries)
    require(parsed_st11 == ST11, "st11 mismatch vs Paper 07")
    return True


def build_cocycle_engine():
    """Construct all 384 states of SL_2(Z[i]/(2+2i)) and verify every algebraic invariant."""
    f2tab = tuple(tuple(gmul(FAC4[j], F24[e]) for e in range(8)) for j in range(3))
    wptab = tuple(tuple(gmul(FAC4[j], WP4[e]) for e in range(8)) for j in range(3))
    zztab = tuple(
        tuple(tuple(gmul(FAC4[j], gmul(Z2[u], Z2[v])) for v in range(8)) for u in range(8))
        for j in range(3)
    )

    sl2mod8 = []
    sl2mod8_idx = {}
    for a in range(8):
        for b in range(8):
            for c in range(8):
                for d in range(8):
                    det = ADD8[MUL8[a][d]][NEG8[MUL8[b][c]]]
                    if det == 1:
                        g = (a, b, c, d)
                        sl2mod8_idx[g] = len(sl2mod8)
                        sl2mod8.append(g)
    require(len(sl2mod8) == 384, f"Expected 384 states, got {len(sl2mod8)}")

    def mat8_mul(g1, g2):
        a1, b1, c1, d1 = g1
        a2, b2, c2, d2 = g2
        return (
            ADD8[MUL8[a1][a2]][MUL8[b1][c2]],
            ADD8[MUL8[a1][b2]][MUL8[b1][d2]],
            ADD8[MUL8[c1][a2]][MUL8[d1][c2]],
            ADD8[MUL8[c1][b2]][MUL8[d1][d2]],
        )

    def act8(g, u, v):
        a, b, c, d = g
        return (ADD8[MUL8[a][u]][MUL8[c][v]], ADD8[MUL8[b][u]][MUL8[d][v]])

    def step_val_T(q, j, u, v):
        if u != 0:
            f = f2tab[j][u]
            return (-(q[0] * f[0] + q[1] * f[1]), -(q[0] * f[1] - q[1] * f[0]))
        if v != 0:
            w = wptab[j][v]
            return (-(q[0] * w[0] - q[1] * w[1]), -(q[0] * w[1] + q[1] * w[0]))
        return (0, 0)

    def w128g_S(g):
        ar, ai = 0, 0
        for j, u, v, wt in ST11:
            u2, v2 = act8(g, u, v)
            val = zztab[j][u2][v2]
            ar += wt * val[0]
            ai += wt * val[1]
        return (ar, ai)

    def w128g_T(g, q):
        ar, ai = 0, 0
        for j, u, v, wt in ST11:
            u2, v2 = act8(g, u, v)
            val = step_val_T(q, j, u2, v2)
            ar += wt * val[0]
            ai += wt * val[1]
        return (ar, ai)

    s_vals = []
    l1_vals = []
    li_vals = []
    col1_to_L = {}
    for g in sl2mod8:
        vs = w128g_S(g)
        vt1 = w128g_T(g, (1, 0))
        vti = w128g_T(g, (0, 1))
        require(vs[1] == 0 and vs[0] % 32 == 0, f"W128g(S) invalid at {g}: {vs}")
        require(vt1[1] == 0 and vt1[0] % 32 == 0, f"W128g(T(1)) invalid at {g}: {vt1}")
        require(vti[1] == 0 and vti[0] % 32 == 0, f"W128g(T(i)) invalid at {g}: {vti}")
        s4 = vs[0] // 32
        l1 = vt1[0] // 32
        li = vti[0] // 32
        require(abs(s4) <= 1, f"|4*s_g| > 1 at {g}: {s4}")
        require(l1 * l1 + li * li <= 4, f"|4*L_g|^2 > 4 at {g}: {(l1, li)}")
        s_vals.append(s4)
        l1_vals.append(l1)
        li_vals.append(li)
        col1 = (g[0], g[2])
        if col1 in col1_to_L:
            require(col1_to_L[col1] == (l1, li), f"L_g depends on second column at {g}")
        else:
            col1_to_L[col1] = (l1, li)

    require(len(col1_to_L) == 48, f"Expected 48 first columns, got {len(col1_to_L)}")

    # Verify odd-odd vanishing of L_g:
    odd_odd_count = 0
    for (ca, cc), lv in col1_to_L.items():
        if (gnorm(REP8[ca]) % 2 == 1) and (gnorm(REP8[cc]) % 2 == 1):
            odd_odd_count += 1
            require(lv == (0, 0), f"Odd-odd column {(ca, cc)} has nonzero L_g={lv}")
    require(odd_odd_count == 16, f"Expected 16 odd-odd columns, got {odd_odd_count}")

    s_mat = (0, 3, 1, 0)
    t_mats = tuple((1, q8, 0, 1) for q8 in range(8))
    mul_s = tuple(sl2mod8_idx[mat8_mul(g, s_mat)] for g in sl2mod8)
    mul_t = tuple(tuple(sl2mod8_idx[mat8_mul(g, t_mats[q8])] for q8 in range(8)) for g in sl2mod8)
    id_idx = sl2mod8_idx[(1, 0, 0, 1)]

    def eval_word_4(g_idx, word):
        acc = 0
        cur = g_idx
        for gen in word:
            if gen == "S":
                acc += s_vals[cur]
                cur = mul_s[cur]
            else:
                acc += gen[0] * l1_vals[cur] + gen[1] * li_vals[cur]
                cur = mul_t[cur][idx8(gen)]
        return acc, cur

    unit_words = {
        (1, 0): (),
        (-1, 0): ("S", "S"),
        (0, 1): ("S", (0, 1), "S", (0, -1), "S", (0, 1)),
        (0, -1): ("S", (0, -1), "S", (0, 1), "S", (0, -1)),
    }
    unit_w4 = {}
    for u, w in unit_words.items():
        tbl = tuple(eval_word_4(gi, w) for gi in range(384))
        for gi in range(384):
            require(tbl[gi][0] == 0, f"W4g(g, D_{u}) != 0 at gi={gi}: {tbl[gi][0]}")
        unit_w4[u] = tbl

    # Verify 8-element left symmetry group {+-I, +-S} (+1) and {+-D_i, +-J} (-1)
    left_plus = []
    left_minus = []
    for h in sl2mod8:
        ok_p = True
        ok_m = True
        for gi, g in enumerate(sl2mod8):
            hgi = sl2mod8_idx[mat8_mul(h, g)]
            if s_vals[hgi] != s_vals[gi] or l1_vals[hgi] != l1_vals[gi] or li_vals[hgi] != li_vals[gi]:
                ok_p = False
            if s_vals[hgi] != -s_vals[gi] or l1_vals[hgi] != -l1_vals[gi] or li_vals[hgi] != -li_vals[gi]:
                ok_m = False
            if not ok_p and not ok_m:
                break
        if ok_p:
            left_plus.append(list(h))
        if ok_m:
            left_minus.append(list(h))
    require(len(left_plus) == 4 and len(left_minus) == 4, "Expected 4+4 left symmetries")

    h_all = [tuple(x) for x in left_plus + left_minus]
    visited = set()
    orbit_count = 0
    for gi, g in enumerate(sl2mod8):
        if gi in visited:
            continue
        orb = {sl2mod8_idx[mat8_mul(h, g)] for h in h_all}
        require(len(orb) == 8, f"Orbit size != 8 at gi={gi}")
        visited |= orb
        orbit_count += 1
    require(orbit_count == 48, f"Expected 48 orbits, got {orbit_count}")

    return {
        "sl2mod8": tuple(sl2mod8),
        "sl2mod8_idx": sl2mod8_idx,
        "s_vals": tuple(s_vals),
        "l1_vals": tuple(l1_vals),
        "li_vals": tuple(li_vals),
        "mul_s": mul_s,
        "mul_t": mul_t,
        "id_idx": id_idx,
        "unit_w4": unit_w4,
        "col1_to_L": col1_to_L,
        "left_plus": left_plus,
        "left_minus": left_minus,
        "orbit_count": orbit_count,
        "odd_odd_zero_cols": odd_odd_count,
    }


def w4g_mat(eng, g_idx, a, b, c, d):
    s_v = eng["s_vals"]
    l1_v = eng["l1_vals"]
    li_v = eng["li_vals"]
    ms = eng["mul_s"]
    mt = eng["mul_t"]
    uw = eng["unit_w4"]
    acc = 0
    cur = g_idx
    while c != (0, 0):
        q, r = divmod_nearest(a, c)
        acc += q[0] * l1_v[cur] + q[1] * li_v[cur]
        cur = mt[cur][idx8(q)]
        acc += s_v[cur]
        cur = ms[cur]
        a, b, c, d = c, d, gneg(r), gneg(gsub(b, gmul(q, d)))
    du, cur = uw[a][cur]
    acc += du
    db = gmul(d, b)
    acc += db[0] * l1_v[cur] + db[1] * li_v[cur]
    cur = mt[cur][idx8(db)]
    return acc, cur


def f4n_g(eng, g_idx, a, b, c, d):
    nc = gnorm(c)
    w4, gP = w4g_mat(eng, g_idx, a, b, c, d)
    ac = gmul(a, gconj(c))
    dc = gmul(d, gconj(c))
    l1_v = eng["l1_vals"]
    li_v = eng["li_vals"]
    return (
        nc * w4
        - (ac[0] * l1_v[g_idx] + ac[1] * li_v[g_idx])
        - (dc[0] * l1_v[gP] + dc[1] * li_v[gP])
    )


def certify_base_case_1_to_20(eng):
    """Exhaustively certify |F_g(P)| <= 3|c|/4 across ALL 296,448 reduced triples with 1 <= N(c) <= 20."""
    norm_max = defaultdict(int)
    norm_counts = defaultdict(int)
    nearest_exact_count = 0
    total_triples = 0

    for cr in range(-4, 5):
        for ci in range(-4, 5):
            c = (cr, ci)
            nc = gnorm(c)
            if not (1 <= nc <= 20):
                continue
            lim = isqrt(nc // 2) + 1
            for ar in range(-lim, lim + 1):
                for ai in range(-lim, lim + 1):
                    a = (ar, ai)
                    if 2 * gnorm(a) > nc:
                        continue
                    g, x, y = egcd_g(a, c)
                    if gnorm(g) != 1:
                        continue
                    ginv = gconj(g)
                    d = gmul(x, ginv)
                    b = gneg(gmul(y, ginv))
                    is_nearest = divmod_nearest(a, c)[0] == (0, 0)
                    if is_nearest:
                        nearest_exact_count += 384
                    for gi in range(384):
                        val = abs(f4n_g(eng, gi, a, b, c, d))
                        total_triples += 1
                        norm_counts[nc] += 1
                        # Exact integer check: (4*N(c)*|F_g(P)|)^2 <= 9 * N(c)^3
                        require(
                            val * val <= 9 * nc * nc * nc,
                            f"|F_g(P)| > 3|c|/4 at c={c}, a={a}, gi={gi}: 4*N(c)*|F|={val}",
                        )
                        if val > norm_max[nc]:
                            norm_max[nc] = val

    max_by_norm = {}
    for nc in sorted(norm_max):
        fr = Fraction(norm_max[nc], 4 * nc)
        max_by_norm[str(nc)] = {
            "triples_checked": norm_counts[nc],
            "max_4N_abs_F": norm_max[nc],
            "max_abs_F_exact": f"{fr.numerator}/{fr.denominator}" if fr.denominator != 1 else str(fr.numerator),
        }

    require(Fraction(norm_max[1], 4) == Fraction(1, 4), "max |F_g| at N=1 != 1/4")
    require(Fraction(norm_max[2], 8) == Fraction(3, 4), "max |F_g| at N=2 != 3/4")
    require(Fraction(norm_max[4], 16) == Fraction(3, 2), "max |F_g| at N=4 != 3/2")
    require(Fraction(norm_max[5], 20) == Fraction(6, 5), "max |F_g| at N=5 != 6/5")

    return {
        "norm_range": [1, 20],
        "total_triples_2Na_le_Nc": total_triples,
        "total_triples_nearest_reduced": nearest_exact_count,
        "violations_of_abs_F_le_sqrt_N": 0,
        "sharp_N1_bound": "1/4",
        "sharp_N2_bound": "3/4",
        "sharp_N4_bound": "3/2",
        "sharp_N5_bound": "6/5",
        "max_by_norm": max_by_norm,
    }


# ---------------------------------------------------------------------------
# Exact 12 closed forms and 5-regime analytical maximizer classification
# ---------------------------------------------------------------------------

def delta2_twice(r: int, s: int) -> int:
    if s % 4 == 0:
        return 0
    q = (r - s - 1) // 4
    return 1 if (q % 2 == 0) else -1


def closed_form_n_inv(n, r: int, s: int) -> int:
    d2 = delta2_twice(r, s)
    eps = 0 if (s % 4 == 0) else 1
    if n == (1, 0):    return 0
    if n == (-1, 0):   return s // 2
    if n == (0, -1):   return (r - s - 1) // 4   # (-i)^{-1} = i
    if n == (0, 1):    return (-r - s + 1) // 4  # i^{-1} = -i
    if n == (1, 1):    return (s + 2 * eps) // 4
    if n == (1, -1):   return (s - 2 * eps) // 4
    if n == (-1, 1):   return (-s - 2 * eps) // 4
    if n == (-1, -1):  return (-s + 2 * eps) // 4
    if n == (2, 0):    return (-s + 2 * d2) // 4
    if n == (-2, 0):   return (s + 2 * d2) // 4
    if n == (0, 2):    return (r - 1 - 2 * d2) // 4
    if n == (0, -2):   return (1 - r - 2 * d2) // 4
    raise ValueError(f"Unsupported n={n}")


def exact_M(r: int, s: int) -> int:
    m1 = abs(s) // 2
    m2 = abs(r - s - 1) // 4
    m3 = abs(-r - s + 1) // 4
    return max(m1, m2, m3)


def predicted_maximizer_set(r: int, s: int):
    """Exact analytical maximizer set inside S_5 for primary c = r + s*i (valid for all N(c) > 289)."""
    M = exact_M(r, s)
    vals = {
        "-1": abs(s // 2),
        "i": abs((r - s - 1) // 4),
        "-i": abs((-r - s + 1) // 4),
        "(2i)^-1": abs(closed_form_n_inv((0, 2), r, s)),
        "(-2i)^-1": abs(closed_form_n_inv((0, -2), r, s)),
    }
    return tuple(k for k in ("-1", "i", "-i", "(2i)^-1", "(-2i)^-1") if vals[k] == M)


def predicted_from_geometric_regime(r: int, s: int):
    """Direct sign-based implementation of Table 1's five geometric regimes (valid for N(c) > 289)."""
    R = r - 1
    if s == 0:
        return ("i", "-i", "(2i)^-1", "(-2i)^-1")
    if abs(s) == 2:
        require(R != 0, f"Unexpected r=1 at |s|=2 for N(c) > 289: c=({r},{s})")
        d2 = delta2_twice(r, s)
        require(d2 in (-1, 1), f"Expected delta2_twice in {{-1,1}} at |s|=2: got {d2}")
        u_tag = "i" if (R * s < 0) else "-i"
        v_tag = "(2i)^-1" if (R * d2 < 0) else "(-2i)^-1"
        return (u_tag, v_tag)
    if abs(R) > abs(s):
        return ("i",) if (R * s < 0) else ("-i",)
    if abs(R) == abs(s):
        return ("-1", "i") if (R * s < 0) else ("-1", "-i")
    return ("-1",)


def classify_regime(r: int, s: int) -> str:
    if s == 0:
        return "real_axis_s_eq_0"
    if abs(s) == 2 and abs(r - 1) > 2:
        return "horizontal_strip_abs_s_eq_2"
    if abs(s) > abs(r - 1):
        return "imaginary_dominant_abs_s_gt_abs_r_minus_1"
    if abs(s) == abs(r - 1):
        return "diagonal_boundary_abs_s_eq_abs_r_minus_1"
    return "real_dominant_abs_s_ge_4"


def k_plus_col_fast(eng, ar: int, ai: int, cr: int, ci: int):
    """Single-loop Euclidean evaluator; returns None if gcd(a, c) != 1, else exact K_+(a, c).

    Precondition: BOTH `(ar, ai)` and `(cr, ci)` MUST be primary Gaussian integers
    (`idx8(a) == idx8(c) == 1`, i.e., congruent to `1 mod 2(1+i)`). Under this precondition,
    after Euclidean descent to `(u, 0)` and diagonal-unit completion, the terminal upper-triangular
    shear `T(d*b)` acts at an odd-odd primary column state where `L_g = (0, 0)` identically.
    """
    idx8_tab = IDX8_TAB
    require(
        idx8_tab[ar & 3][ai & 3] == 1 and idx8_tab[cr & 3][ci & 3] == 1,
        f"k_plus_col_fast requires primary column (a, c), got ({(ar, ai)}, {(cr, ci)})",
    )
    l1_v = eng["l1_vals"]
    li_v = eng["li_vals"]
    s_v = eng["s_vals"]
    ms = eng["mul_s"]
    mt = eng["mul_t"]
    acc = 0
    cur = eng["id_idx"]
    while cr or ci:
        nb = cr * cr + ci * ci
        nb2 = nb + nb
        qr = (2 * (ar * cr + ai * ci) + nb) // nb2
        qi = (2 * (ai * cr - ar * ci) + nb) // nb2
        rr = ar - (qr * cr - qi * ci)
        ri = ai - (qr * ci + qi * cr)
        acc += qr * l1_v[cur] + qi * li_v[cur]
        cur = mt[cur][idx8_tab[qr & 3][qi & 3]]
        acc += s_v[cur]
        cur = ms[cur]
        ar, ai = cr, ci
        cr, ci = -rr, -ri
    if ar * ar + ai * ai != 1:
        return None
    # W4g(g, D_u) == 0 for all 384 states g and all 4 units u (already certified!)
    require((acc & 3) == 0, f"Non-integral K_+ (4*K={acc})")
    return acc >> 2


def certify_12_closed_forms(eng, norm_limit: int = 1000):
    n12 = (
        (1, 0), (-1, 0), (0, -1), (0, 1),
        (1, 1), (1, -1), (-1, 1), (-1, -1),
        (2, 0), (-2, 0), (0, 2), (0, -2),
    )
    lim = isqrt(norm_limit)
    moduli_checked = 0
    evals_checked = 0
    for r in range(-lim, lim + 1):
        for s in range(-lim, lim + 1):
            nc = r * r + s * s
            if nc < 5 or nc > norm_limit or idx8((r, s)) != 1:
                continue
            moduli_checked += 1
            c = (r, s)
            for n in n12:
                g, x, _ = egcd_g(n, c)
                require(gnorm(g) == 1, f"n={n} not coprime to primary c={c}")
                k = gmul(x, gconj(g))
                ti = idx8((1 - k[0], -k[1]))
                a = gadd(k, gmul(REP8[ti], c))
                require(idx8(a) == 1, "primary lift failed")
                val = k_plus_col_fast(eng, a[0], a[1], r, s)
                pred = closed_form_n_inv(n, r, s)
                require(val == pred, f"Closed-form mismatch at n={n}, c={c}: {val} != {pred}")
                evals_checked += 1
    return {
        "norm_limit": norm_limit,
        "primary_moduli_checked": moduli_checked,
        "total_evaluations_checked": evals_checked,
        "mismatches": 0,
    }


def tag_in_s5(x: int, y: int, r: int, s: int, nc: int):
    """Return all tags in S_5 = {-1, i, -i, (2i)^{-1}, (-2i)^{-1}} congruent to (x, y) mod (r, s)."""
    tags = []
    for tag, kr, ki in (("-1", -1, 0), ("i", 0, 1), ("-i", 0, -1)):
        dr = x - kr
        di = y - ki
        if (dr * r + di * s) % nc == 0 and (di * r - dr * s) % nc == 0:
            tags.append(tag)
    for tag, nr, ni in (("(2i)^-1", 0, 2), ("(-2i)^-1", 0, -2)):
        pr = nr * x - ni * y - 1
        pi = nr * y + ni * x
        if (pr * r + pi * s) % nc == 0 and (pi * r - pr * s) % nc == 0:
            tags.append(tag)
    return tags


def check_tail_maxima(best_by_norm: dict[int, Fraction], nmax: int) -> None:
    """Compare suffix maxima with Corollary 1.4 wherever a record lies in the census."""
    best = Fraction(0)
    for cutoff in range(nmax, -1, -1):
        best = max(best, best_by_norm.get(cutoff, 0))
        # Least t >= 0 with (17 + 20t)^2 >= cutoff, including perfect squares.
        t = 0 if cutoff <= 289 else (isqrt(cutoff - 1) - 17) // 20 + 1
        if (17 + 20 * t) ** 2 <= nmax:
            expected = Fraction(4 * (t + 1), 5 * t + 4)
            require(best == expected, f"Tail at {cutoff}: observed {best}, expected {expected}")


def certify_finite_census(eng, nmax: int = 4224, sub_nmax: int = 2400):
    """Exhaustively certify ALL primary Gaussian moduli in 5 <= N(c) <= nmax."""
    idx8_tab = IDX8_TAB
    l1_v = eng["l1_vals"]
    li_v = eng["li_vals"]
    s_v = eng["s_vals"]
    ms = eng["mul_s"]
    mt = eng["mul_t"]
    id_idx = eng["id_idx"]
    rep_r = REP8_R
    rep_i = REP8_I

    lim = isqrt(nmax)
    mod_count = 0
    class_count = 0
    sub_mod_count = 0
    sub_class_count = 0
    sporadic_catalog = []
    regime_counts_gt289 = Counter()
    multiplicity_counts_gt289 = Counter()
    subset_counts_gt289 = Counter()

    # Exact rational tracking of max_{k not in S_5} |K_+(k, c)| / M(c) for N(c) > 289
    max_second_ratio = Fraction(0, 1)
    max_second_witness = None
    best_by_norm = {}
    # Track the exact excess over (4/5)M for N(c) > 289.
    max_excess_over_four_fifths_M = Fraction(-1000, 1)
    max_excess_witness = None

    for r in range(-lim, lim + 1):
        rr_c = r * r
        for s in range(-lim, lim + 1):
            nc = rr_c + s * s
            if nc < 5 or nc > nmax:
                continue
            if idx8_tab[r & 3][s & 3] != 1:
                continue
            mod_count += 1
            in_sub = nc <= sub_nmax
            if in_sub:
                sub_mod_count += 1

            M = exact_M(r, s)
            g = gcd(abs(r), abs(s))
            xlim = nc // g
            ylim = g

            best = -1
            best_outside_s5 = -1
            best_outside_k = None
            in5_max_tags = set()
            extra_max_list = []
            local_classes = 0
            sharp_rows = set()

            for x in range(xlim):
                for y in range(ylim):
                    ti = idx8_tab[(1 - x) & 3][(-y) & 3]
                    tr = rep_r[ti]
                    ti_i = rep_i[ti]
                    ar = x + tr * r - ti_i * s
                    ai = y + tr * s + ti_i * r
                    cr = r
                    ci = s
                    acc = 0
                    cur = id_idx
                    while cr or ci:
                        nb = cr * cr + ci * ci
                        nb2 = nb + nb
                        qr = (2 * (ar * cr + ai * ci) + nb) // nb2
                        qi = (2 * (ai * cr - ar * ci) + nb) // nb2
                        rr = ar - (qr * cr - qi * ci)
                        ri = ai - (qr * ci + qi * cr)
                        acc += qr * l1_v[cur] + qi * li_v[cur]
                        cur = mt[cur][idx8_tab[qr & 3][qi & 3]]
                        acc += s_v[cur]
                        cur = ms[cur]
                        ar = cr
                        ai = ci
                        cr = -rr
                        ci = -ri
                    if ar * ar + ai * ai != 1:
                        continue
                    local_classes += 1
                    require((acc & 3) == 0, f"Non-integral K_+ at c=({r},{s}), k=({x},{y})")
                    kval = acc >> 2
                    aval = -kval if kval < 0 else kval
                    if aval > best:
                        best = aval
                    require(
                        aval <= M,
                        f"VIOLATION |K_+|={aval} > M={M} at c=({r},{s}), k=({x},{y})",
                    )
                    if aval != M and aval <= best_outside_s5 and 5 * aval < 4 * M + 4:
                        continue
                    tags = tag_in_s5(x, y, r, s, nc)
                    if aval == M:
                        if tags:
                            for t in tags:
                                in5_max_tags.add(t)
                        else:
                            extra_max_list.append({"k": [x, y], "K": kval})
                    if not tags:
                        if aval > best_outside_s5:
                            best_outside_s5 = aval
                            best_outside_k = [x, y]
                        if 5 * aval >= 4 * M + 4:
                            require(5 * aval == 4 * M + 4, f"Sharp bound failed at {(r, s)}, {(x, y)}")
                            sharp_rows.add((x, y, kval))

            # For these real moduli the enumeration rectangle is [0,r) x [0,r).
            expected = set()
            if s == 0 and r >= 17 and r % 20 == 17:
                inv = pow(5, -1, r)
                for sign in (-1, 1):
                    value = sign * ((r + 3) // 5)
                    expected.add((1, (2 * sign) % r, value))
                    expected.add((inv, (-2 * sign * inv) % r, value))
            require(sharp_rows == expected, f"Sharp equality at {(r, s)}: {sharp_rows} != {expected}")
            if best_outside_s5 >= 0:
                best_by_norm[nc] = max(best_by_norm.get(nc, 0), Fraction(best_outside_s5, M))
            class_count += local_classes
            if in_sub:
                sub_class_count += local_classes
            require(best == M, f"Non-attainment at c=({r},{s}): best={best} != M={M}")

            if extra_max_list:
                require(nc <= 289, f"Unexpected sporadic maximizer at N(c)={nc} > 289: c=({r},{s})")
                sporadic_catalog.append({
                    "c": [r, s],
                    "norm": nc,
                    "M": M,
                    "in_S5_maximizer_tags": sorted(in5_max_tags),
                    "extra_maximizers": extra_max_list,
                })
            elif nc > 289:
                pred_set = predicted_maximizer_set(r, s)
                geom_set = predicted_from_geometric_regime(r, s)
                obs_set = tuple(t for t in ("-1", "i", "-i", "(2i)^-1", "(-2i)^-1") if t in in5_max_tags)
                require(
                    geom_set == pred_set,
                    f"Geometric vs closed-form regime mismatch at c=({r},{s}): geom={geom_set} != pred={pred_set}",
                )
                require(
                    obs_set == pred_set,
                    f"Regime mismatch at c=({r},{s}): observed={obs_set} != predicted={pred_set}",
                )
                regime_counts_gt289[classify_regime(r, s)] += 1
                multiplicity_counts_gt289[str(len(obs_set))] += 1
                subset_counts_gt289[",".join(obs_set)] += 1

                if best_outside_s5 >= 0:
                    ratio = Fraction(best_outside_s5, M)
                    if ratio > max_second_ratio:
                        max_second_ratio = ratio
                        max_second_witness = {
                            "c": [r, s],
                            "norm": nc,
                            "M": M,
                            "max_outside_S5": best_outside_s5,
                            "sample_k": best_outside_k,
                            "ratio_exact": f"{ratio.numerator}/{ratio.denominator}",
                        }
                    exc = Fraction(best_outside_s5, 1) - Fraction(4 * M, 5)
                    if exc > max_excess_over_four_fifths_M:
                        max_excess_over_four_fifths_M = exc
                        max_excess_witness = {
                            "c": [r, s],
                            "norm": nc,
                            "M": M,
                            "max_outside_S5": best_outside_s5,
                            "excess_exact": f"{exc.numerator}/{exc.denominator}",
                        }

    check_tail_maxima(best_by_norm, nmax)
    sporadic_catalog.sort(key=lambda d: (d["norm"], d["c"][0], d["c"][1]))
    require(len(sporadic_catalog) == 13, f"Expected 13 sporadic moduli, got {len(sporadic_catalog)}")

    return {
        "benchmark_lt_2401": {
            "norm_range": [5, sub_nmax],
            "primary_moduli": sub_mod_count,
            "coprime_classes": sub_class_count,
            "violations": 0,
            "non_attainments": 0,
        },
        "full_lt_4225": {
            "norm_range": [5, nmax],
            "primary_moduli": mod_count,
            "coprime_classes": class_count,
            "violations": 0,
            "non_attainments": 0,
            "sporadic_moduli_count": len(sporadic_catalog),
            "max_sporadic_norm": max(d["norm"] for d in sporadic_catalog),
            "moduli_gt_289_checked": sum(regime_counts_gt289.values()),
            "regime_mismatches_gt_289": 0,
        },
        "sporadic_moduli_catalog": sporadic_catalog,
        "regime_counts_289_lt_N_lt_4225": dict(sorted(regime_counts_gt289.items())),
        "multiplicity_counts_289_lt_N_lt_4225": dict(sorted(multiplicity_counts_gt289.items())),
        "maximizer_subset_counts_289_lt_N_lt_4225": dict(sorted(subset_counts_gt289.items())),
        "second_tier_gt_289": {
            "max_ratio_outside_S5_over_M": max_second_witness,
            "max_excess_outside_S5_over_four_fifths_M": max_excess_witness,
        },
    }


def build_certificates(paper07_lean_dir: Path) -> dict:
    require(
        paper07_lean_dir.is_dir(),
        f"Missing required upstream Paper 07 Lean directory: {paper07_lean_dir}",
    )
    p07_checked = cross_check_paper07_tables(paper07_lean_dir)
    require(p07_checked, "Upstream Paper 07 table authentication failed")

    eng = build_cocycle_engine()
    s_dist = Counter(eng["s_vals"])
    l_state_dist = Counter(zip(eng["l1_vals"], eng["li_vals"]))
    l_col_dist = Counter(eng["col1_to_L"].values())

    base_case = certify_base_case_1_to_20(eng)
    closed_forms = certify_12_closed_forms(eng, norm_limit=1000)
    census = certify_finite_census(eng, nmax=4224, sub_nmax=2400)

    return {
        "schema_version": "paper20_v1",
        "paper07_lean_tables_cross_checked": p07_checked,
        "cocycle_384_state": {
            "group_order": 384,
            "distinct_first_columns": 48,
            "all_W128g_generators_real_and_div_by_32": True,
            "all_W4g_D_u_zero": True,
            "odd_odd_first_columns_count": eng["odd_odd_zero_cols"],
            "all_odd_odd_columns_have_L_eq_0": True,
            "left_symmetry_plus_count": len(eng["left_plus"]),
            "left_symmetry_minus_count": len(eng["left_minus"]),
            "left_symmetry_plus_elements": eng["left_plus"],
            "left_symmetry_minus_elements": eng["left_minus"],
            "distinct_state_orbits": eng["orbit_count"],
            "four_s_g_distribution": {str(k): v for k, v in sorted(s_dist.items())},
            "four_L_g_distribution_over_384_states": {
                f"({k[0]},{k[1]})": v for k, v in sorted(l_state_dist.items())
            },
            "four_L_g_distribution_over_48_columns": {
                f"({k[0]},{k[1]})": v for k, v in sorted(l_col_dist.items())
            },
        },
        "normalized_remainder_base_case": base_case,
        "closed_forms_12_classes": closed_forms,
        "finite_census": census,
    }


def serialize_certificates(data: dict) -> str:
    return json.dumps(data, indent=2, sort_keys=True) + "\n"


def main() -> None:
    paper20_dir = Path(__file__).resolve().parent.parent
    paper07_lean = paper20_dir.parent.joinpath("07-modular-curve-reciprocity-tower", "lean")
    certs = build_certificates(paper07_lean)
    payload = serialize_certificates(certs)
    out_path = paper20_dir.joinpath("results", "paper20_certificates.json")
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(payload, encoding="utf-8")
    digest = hashlib.sha256(payload.encode("utf-8")).hexdigest()
    print(f"Wrote {out_path} ({len(payload)} bytes)")
    print(f"SHA-256: {digest}")
    print(f"Paper 07 Lean tables cross-checked: {certs['paper07_lean_tables_cross_checked']}")
    print(f"Base case 1<=N<=20 triples: {certs['normalized_remainder_base_case']['total_triples_2Na_le_Nc']}")
    print(f"Census 5<=N<4225: {certs['finite_census']['full_lt_4225']}")
    print(f"Second tier >289: {certs['finite_census']['second_tier_gt_289']}")


if __name__ == "__main__":
    main()
