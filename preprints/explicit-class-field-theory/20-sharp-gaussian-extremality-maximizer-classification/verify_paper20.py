#!/usr/bin/env python3
"""Verification harness for Paper 20:
Maxima and Limiting Laws for Gaussian Elliptic Reciprocity Symbols.

Contains TWO distinct verification layers:
1. Independent second implementation (`IndepGaussianEngine`, using separate quotient
   arithmetic, Euclidean tie-breaking, matrix completion, and residue enumeration from
   `src/certify_paper20.py`, while implementing the same Paper 07 generator laws and
   Table 1 classification specification):
   - Encodes Z[i]/(2+2i) via the alternative quotient isomorphism (x - y mod 4, y mod 2),
   - Reconstructs all 384 states of SL_2(Z[i]/(2+2i)) independently and cross-checks
     every generator value against `certify_paper20.py`,
   - Evaluates K_+(a, c) via explicit SL_2(Z[i]) matrix completion and opposite
     nearest-Gaussian tie-breaking (half-integers rounded toward -infinity, retaining
     the terminal upper-triangular shear),
   - Enumerates Z[i]/cZ[i] via the centered Gaussian fundamental square
     (-N < 2*Re(z*conj(c)) <= N, -N < 2*Im(z*conj(c)) <= N) rather than the
     (N/g) x g rectangle,
   - Independently verifies:
     * all 384 states of SL_2(Z[i]/(2+2i)),
     * all 12 closed forms across all primary moduli in 5 <= N(c) <= 300,
     * both norm-5 moduli c = -1 +- 2i (exact maximizer sets {-1, +-i} and S_5 exhaustion),
     * all 13 sporadic moduli (exhaustive centered-square sweep on each),
     * the second-tier witness c = 37 (k = 1 + 2i -> K_+ = 8, ratio 8/9) and c = 101,
     * all 9 primary boundary moduli of norm EXACTLY 4225 (25,536 coprime classes)
       directly against Table 1's five geometric regime rules.
2. Deterministic replay & SHA-256 authentication of `results/paper20_certificates.json`:
   - Default (`python3 -BO verify_paper20.py`): authenticates archived SHA-256,
     cross-checks Paper 07 Lean lookup tables verbatim (complete-consumption parser),
     runs all independent second-implementation checks above, and replays all
     296,448 base-case triples (1 <= N(c) <= 20).
   - Full (`python3 -BO verify_paper20.py --full`): additionally rebuilds the entire
     1,655-modulus / 3,094,160-class census (5 <= N(c) < 4225) from scratch and
     verifies bit-identical byte and SHA-256 equality with the archived certificate.

Zero `assert` statements, zero floating-point literals, zero true-division (`/` or `/=`)
AST operators, and zero `float` references in `Name`, `Attribute`, `alias`, `keyword`,
or `MatchClass.kwd_attrs` AST nodes across Paper 20's Python scripts (automatically
checked via AST inspection in `verify_paper20.py`, using `Path.joinpath` for filesystem
paths and exact integer `//` or `Fraction` everywhere; all verification checks use
`require()` so they remain active even under `python3 -BO`, which disables Python
`assert`). Zero third-party dependencies.
"""

import argparse
import ast
import hashlib
import json
import sys
from fractions import Fraction
from math import isqrt
from pathlib import Path

PAPER20_DIR = Path(__file__).resolve().parent
SRC_DIR = PAPER20_DIR.joinpath("src")
sys.path.insert(0, str(SRC_DIR))

from certify_paper20 import (  # noqa: E402
    F24,
    FAC4,
    ST11,
    WP4,
    Z2,
    build_certificates,
    build_cocycle_engine,
    certify_base_case_1_to_20,
    cross_check_paper07_tables,
    require,
    serialize_certificates,
)

EXPECTED_CERT_SHA256 = "5d0d5af2e512a435a49b89deb607b4baa1e8fffcf6ba6d94c46da8069fdd9a9e"


# ===========================================================================
# Independent Second Implementation
# ===========================================================================

# Alternative quotient encoding of Z[i]/(2+2i):
#   phi(x + y*i) = ((x - y) % 4, y % 2) in (Z/4Z) x (Z/2Z).
# Bijection to Paper 07's Fin 8 table indices (used solely at table lookup):
_UV_TO_FIN8 = {
    (0, 0): 0,  # 0
    (1, 0): 1,  # 1
    (2, 0): 2,  # 2
    (3, 0): 3,  # -1
    (3, 1): 4,  # i
    (0, 1): 5,  # 1 + i
    (1, 1): 6,  # -i
    (2, 1): 7,  # -1 + i
}
_FIN8_TO_UV = {v: k for k, v in _UV_TO_FIN8.items()}
_ALL_UV = tuple(_FIN8_TO_UV[i] for i in range(8))


def _indep_phi(x: int, y: int) -> tuple[int, int]:
    return ((x - y) & 3, y & 1)


def _indep_rep(uv: tuple[int, int]) -> tuple[int, int]:
    u, v = uv
    return (u + v, v)


def _indep_add_uv(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    return ((a[0] + b[0]) & 3, (a[1] + b[1]) & 1)


def _indep_neg_uv(a: tuple[int, int]) -> tuple[int, int]:
    return ((-a[0]) & 3, a[1])


def _indep_mul_uv(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    x1, y1 = a[0] + a[1], a[1]
    x2, y2 = b[0] + b[1], b[1]
    re = x1 * x2 - y1 * y2
    im = x1 * y2 + y1 * x2
    return ((re - im) & 3, im & 1)


def _indep_divmod_down(a: tuple[int, int], b: tuple[int, int]):
    """Gaussian division with OPPOSITE half-integer tie-breaking (ties rounded toward -inf)."""
    nb = b[0] * b[0] + b[1] * b[1]
    require(nb > 0, "indep division by zero")
    re = a[0] * b[0] + a[1] * b[1]
    im = a[1] * b[0] - a[0] * b[1]
    qr = (2 * re + nb - 1) // (2 * nb)
    qi = (2 * im + nb - 1) // (2 * nb)
    rr = a[0] - (qr * b[0] - qi * b[1])
    ri = a[1] - (qr * b[1] + qi * b[0])
    require(2 * (rr * rr + ri * ri) <= nb, "indep divmod norm bound violated")
    return (qr, qi), (rr, ri)


def _indep_egcd(a: tuple[int, int], b: tuple[int, int]):
    u0, v0 = (1, 0), (0, 0)
    u1, v1 = (0, 0), (1, 0)
    while b != (0, 0):
        q, r = _indep_divmod_down(a, b)
        a, b = b, r
        u0, u1 = u1, (u0[0] - (q[0] * u1[0] - q[1] * u1[1]), u0[1] - (q[0] * u1[1] + q[1] * u1[0]))
        v0, v1 = v1, (v0[0] - (q[0] * v1[0] - q[1] * v1[1]), v0[1] - (q[0] * v1[1] + q[1] * v1[0]))
    return a, u0, v0


class IndepGaussianEngine:
    """Separate 384-state SL_2(Z[i]/(2+2i)) cocycle & evaluator in (u, v) quotient coordinates."""

    def __init__(self) -> None:
        # Build lookup tables indexed by (u, v) in (Z/4Z) x (Z/2Z)
        def cmul(z1, z2):
            return (z1[0] * z2[0] - z1[1] * z2[1], z1[0] * z2[1] + z1[1] * z2[0])

        f2_uv = [{uv: cmul(FAC4[j], F24[_UV_TO_FIN8[uv]]) for uv in _ALL_UV} for j in range(3)]
        wp_uv = [{uv: cmul(FAC4[j], WP4[_UV_TO_FIN8[uv]]) for uv in _ALL_UV} for j in range(3)]
        zz_uv = [
            {(u, v): cmul(FAC4[j], cmul(Z2[_UV_TO_FIN8[u]], Z2[_UV_TO_FIN8[v]])) for u in _ALL_UV for v in _ALL_UV}
            for j in range(3)
        ]
        st11_uv = tuple((j, _FIN8_TO_UV[u], _FIN8_TO_UV[v], wt) for j, u, v, wt in ST11)

        one_uv = (1, 0)
        zero_uv = (0, 0)
        states = []
        for a in _ALL_UV:
            for b in _ALL_UV:
                for c in _ALL_UV:
                    for d in _ALL_UV:
                        det = _indep_add_uv(_indep_mul_uv(a, d), _indep_neg_uv(_indep_mul_uv(b, c)))
                        if det == one_uv:
                            states.append((a, b, c, d))
        require(len(states) == 384, f"Indep engine expected 384 states, got {len(states)}")
        self.states = tuple(states)
        self.state_idx = {st: idx for idx, st in enumerate(states)}

        def mat_mul(g1, g2):
            a1, b1, c1, d1 = g1
            a2, b2, c2, d2 = g2
            return (
                _indep_add_uv(_indep_mul_uv(a1, a2), _indep_mul_uv(b1, c2)),
                _indep_add_uv(_indep_mul_uv(a1, b2), _indep_mul_uv(b1, d2)),
                _indep_add_uv(_indep_mul_uv(c1, a2), _indep_mul_uv(d1, c2)),
                _indep_add_uv(_indep_mul_uv(c1, b2), _indep_mul_uv(d1, d2)),
            )

        def act_row(g, u, v):
            a, b, c, d = g
            return (
                _indep_add_uv(_indep_mul_uv(a, u), _indep_mul_uv(c, v)),
                _indep_add_uv(_indep_mul_uv(b, u), _indep_mul_uv(d, v)),
            )

        def eval_T_step(q, j, u, v):
            if u != zero_uv:
                f = f2_uv[j][u]
                return (-(q[0] * f[0] + q[1] * f[1]), -(q[0] * f[1] - q[1] * f[0]))
            if v != zero_uv:
                w = wp_uv[j][v]
                return (-(q[0] * w[0] - q[1] * w[1]), -(q[0] * w[1] + q[1] * w[0]))
            return (0, 0)

        s4 = []
        l1 = []
        li = []
        for g in states:
            sr = si = t1r = t1i = tir = tii = 0
            for j, u, v, wt in st11_uv:
                u2, v2 = act_row(g, u, v)
                zv = zz_uv[j][(u2, v2)]
                sr += wt * zv[0]
                si += wt * zv[1]
                v1 = eval_T_step((1, 0), j, u2, v2)
                t1r += wt * v1[0]
                t1i += wt * v1[1]
                vi = eval_T_step((0, 1), j, u2, v2)
                tir += wt * vi[0]
                tii += wt * vi[1]
            require(si == 0 and sr % 32 == 0, f"Indep S integrality fail at {g}")
            require(t1i == 0 and t1r % 32 == 0, f"Indep T(1) integrality fail at {g}")
            require(tii == 0 and tir % 32 == 0, f"Indep T(i) integrality fail at {g}")
            s4.append(sr // 32)
            l1.append(t1r // 32)
            li.append(tir // 32)

        self.s4 = tuple(s4)
        self.l1 = tuple(l1)
        self.li = tuple(li)
        s_mat = (zero_uv, (3, 0), one_uv, zero_uv)
        self.mul_s = tuple(self.state_idx[mat_mul(g, s_mat)] for g in states)
        self.mul_t = tuple(
            {uv: self.state_idx[mat_mul(g, (one_uv, uv, zero_uv, one_uv))] for uv in _ALL_UV}
            for g in states
        )
        self.id_idx = self.state_idx[(one_uv, zero_uv, zero_uv, one_uv)]

        # Precompute diagonal unit transitions D_u explicitly from S, T words
        unit_words = {
            (1, 0): (),
            (-1, 0): ("S", "S"),
            (0, 1): ("S", (0, 1), "S", (0, -1), "S", (0, 1)),
            (0, -1): ("S", (0, -1), "S", (0, 1), "S", (0, -1)),
        }
        self.unit_step = {}
        for u, word in unit_words.items():
            tbl = []
            for gi in range(384):
                acc = 0
                cur = gi
                for gen in word:
                    if gen == "S":
                        acc += self.s4[cur]
                        cur = self.mul_s[cur]
                    else:
                        acc += gen[0] * self.l1[cur] + gen[1] * self.li[cur]
                        cur = self.mul_t[cur][_indep_phi(gen[0], gen[1])]
                require(acc == 0, f"Indep W4g(D_{u}) != 0 at gi={gi}")
                tbl.append(cur)
            self.unit_step[u] = tuple(tbl)

    def eval_k_plus_full_matrix(self, k: tuple[int, int], c: tuple[int, int]):
        """Return None if gcd(k, c) != 1, else exact K_+(k, c) via explicit SL_2(Z[i])
        matrix completion (a, b, c, d), opposite tie-breaking, and full terminal shear."""
        require(_indep_phi(c[0], c[1]) == (1, 0), f"Non-primary modulus c={c}")
        g, x, y = _indep_egcd(k, c)
        if g[0] * g[0] + g[1] * g[1] != 1:
            return None
        # Lift k to primary a = k + t*c with t = rep(phi(1 - k))
        t = _indep_rep(_indep_phi(1 - k[0], -k[1]))
        a = (k[0] + t[0] * c[0] - t[1] * c[1], k[1] + t[0] * c[1] + t[1] * c[0])
        require(_indep_phi(a[0], a[1]) == (1, 0), "Indep primary lift failed")
        # Complete (a, c) explicitly to M = [[a, b], [c, d]] in SL_2(Z[i])
        g2, x2, y2 = _indep_egcd(a, c)
        require(g2[0] * g2[0] + g2[1] * g2[1] == 1, "Indep primary column not coprime")
        ginv = (g2[0], -g2[1])
        d = (x2[0] * ginv[0] - x2[1] * ginv[1], x2[0] * ginv[1] + x2[1] * ginv[0])
        b = (-(y2[0] * ginv[0] - y2[1] * ginv[1]), -(y2[0] * ginv[1] + y2[1] * ginv[0]))
        det_r = (a[0] * d[0] - a[1] * d[1]) - (b[0] * c[0] - b[1] * c[1])
        det_i = (a[0] * d[1] + a[1] * d[0]) - (b[0] * c[1] + b[1] * c[0])
        require((det_r, det_i) == (1, 0), "Indep matrix completion det != 1")

        # Full Euclidean factorization of [[a, b], [c, d]] with opposite tie-breaking
        acc = 0
        cur = self.id_idx
        ca, cb, cc, cd = a, b, c, d
        while cc != (0, 0):
            q, r = _indep_divmod_down(ca, cc)
            acc += q[0] * self.l1[cur] + q[1] * self.li[cur]
            cur = self.mul_t[cur][_indep_phi(q[0], q[1])]
            acc += self.s4[cur]
            cur = self.mul_s[cur]
            nb_r = -(cb[0] - (q[0] * cd[0] - q[1] * cd[1]))
            nb_i = -(cb[1] - (q[0] * cd[1] + q[1] * cd[0]))
            ca, cb, cc, cd = cc, cd, (-r[0], -r[1]), (nb_r, nb_i)
        cur = self.unit_step[ca][cur]
        # Explicitly include terminal upper-triangular shear T(d*b)
        db = (cd[0] * cb[0] - cd[1] * cb[1], cd[0] * cb[1] + cd[1] * cb[0])
        acc += db[0] * self.l1[cur] + db[1] * self.li[cur]
        require(acc % 4 == 0, f"Indep non-integral K_+: 4K={acc}")
        return acc // 4


def _indep_centered_square_residues(r: int, s: int) -> list[tuple[int, int]]:
    """Enumerate Z[i]/(r + s*i)Z[i] using the centered Gaussian fundamental square
    -N < 2*Re(z*conj(c)) <= N, -N < 2*Im(z*conj(c)) <= N (independent of the N/g x g rectangle)."""
    nc = r * r + s * s
    bound = (abs(r) + abs(s)) // 2 + 1
    reps = []
    for x in range(-bound, bound + 1):
        for y in range(-bound, bound + 1):
            u2 = 2 * (x * r + y * s)
            v2 = 2 * (y * r - x * s)
            if -nc < u2 <= nc and -nc < v2 <= nc:
                reps.append((x, y))
    require(len(reps) == nc, f"Centered fundamental square gave {len(reps)} != {nc} reps for ({r},{s})")
    return reps


def _indep_s5_tags(z: tuple[int, int], c: tuple[int, int]) -> list[str]:
    x, y = z
    r, s = c
    nc = r * r + s * s
    tags = []
    for tag, kr, ki in (("-1", -1, 0), ("i", 0, 1), ("-i", 0, -1)):
        dr, di = x - kr, y - ki
        if (dr * r + di * s) % nc == 0 and (di * r - dr * s) % nc == 0:
            tags.append(tag)
    for tag, nr, ni in (("(2i)^-1", 0, 2), ("(-2i)^-1", 0, -2)):
        pr, pi = nr * x - ni * y - 1, nr * y + ni * x
        if (pr * r + pi * s) % nc == 0 and (pi * r - pr * s) % nc == 0:
            tags.append(tag)
    return tags


def _indep_table1_predicted(r: int, s: int) -> tuple[str, ...]:
    """Direct independent implementation of Table 1's five geometric regimes (for N(c) > 289)."""
    R = r - 1
    if s == 0:
        return ("i", "-i", "(2i)^-1", "(-2i)^-1")
    if abs(s) == 2:
        d2 = 1 if (((r - s - 1) // 4) % 2 == 0) else -1
        u = "i" if (R * s < 0) else "-i"
        v = "(2i)^-1" if (R * d2 < 0) else "(-2i)^-1"
        return (u, v)
    if abs(R) > abs(s):
        return ("i",) if (R * s < 0) else ("-i",)
    if abs(R) == abs(s):
        return ("-1", "i") if (R * s < 0) else ("-1", "-i")
    return ("-1",)


def _indep_M(r: int, s: int) -> int:
    return max(abs(s) // 2, abs(r - s - 1) // 4, abs(-r - s + 1) // 4)


def _indep_closed_form(n: tuple[int, int], r: int, s: int) -> int:
    eps = 0 if (s % 4 == 0) else 1
    d2 = 0 if (s % 4 == 0) else (1 if (((r - s - 1) // 4) % 2 == 0) else -1)
    table = {
        (1, 0): 0,
        (-1, 0): s // 2,
        (0, -1): (r - s - 1) // 4,
        (0, 1): (-r - s + 1) // 4,
        (1, 1): (s + 2 * eps) // 4,
        (1, -1): (s - 2 * eps) // 4,
        (-1, 1): (-s - 2 * eps) // 4,
        (-1, -1): (-s + 2 * eps) // 4,
        (2, 0): (-s + 2 * d2) // 4,
        (-2, 0): (s + 2 * d2) // 4,
        (0, 2): (r - 1 - 2 * d2) // 4,
        (0, -2): (1 - r - 2 * d2) // 4,
    }
    return table[n]


def run_independent_cross_checks(eng_primary: dict, cert: dict) -> None:
    """Run all independent second-implementation checks (no shared arithmetic or enumeration)."""
    indep = IndepGaussianEngine()

    # 1. Cross-check all 384 states of SL_2(Z[i]/(2+2i)) between the two engines
    for gi, g8 in enumerate(eng_primary["sl2mod8"]):
        g_uv = tuple(_FIN8_TO_UV[x] for x in g8)
        ji = indep.state_idx[g_uv]
        require(indep.s4[ji] == eng_primary["s_vals"][gi], f"384-state s4 mismatch at {g8}")
        require(indep.l1[ji] == eng_primary["l1_vals"][gi], f"384-state l1 mismatch at {g8}")
        require(indep.li[ji] == eng_primary["li_vals"][gi], f"384-state li mismatch at {g8}")

    # 2. Cross-check all 12 closed forms on all primary moduli in 5 <= N(c) <= 300
    n12 = (
        (1, 0), (-1, 0), (0, -1), (0, 1),
        (1, 1), (1, -1), (-1, 1), (-1, -1),
        (2, 0), (-2, 0), (0, 2), (0, -2),
    )
    lim300 = isqrt(300)
    for r in range(-lim300, lim300 + 1):
        for s in range(-lim300, lim300 + 1):
            nc = r * r + s * s
            if not (5 <= nc <= 300) or _indep_phi(r, s) != (1, 0):
                continue
            for n in n12:
                g, x, _ = _indep_egcd(n, (r, s))
                require(g[0] * g[0] + g[1] * g[1] == 1, f"n={n} not coprime to ({r},{s})")
                k = (x[0] * g[0] + x[1] * g[1], x[1] * g[0] - x[0] * g[1])
                val = indep.eval_k_plus_full_matrix(k, (r, s))
                require(val == _indep_closed_form(n, r, s), f"Indep closed-form mismatch at n={n}, c=({r},{s})")

    # 3. Independently verify both norm-5 moduli c = -1 +- 2i:
    #    M(-1 + 2i) = {-1, i}, M(-1 - 2i) = {-1, -i}, and S_5 exhausts all 4 invertible classes.
    for c_n5, exp_max in (((-1, 2), {(-1, 0), (0, 1)}), ((-1, -2), {(-1, 0), (0, -1)})):
        reps = _indep_centered_square_residues(c_n5[0], c_n5[1])
        inv_cnt = 0
        max_classes = set()
        for z in reps:
            kv = indep.eval_k_plus_full_matrix(z, c_n5)
            if kv is None:
                continue
            inv_cnt += 1
            tags = _indep_s5_tags(z, c_n5)
            require(len(tags) >= 1, f"At N=5, invertible class {z} missing from S_5({c_n5})")
            if abs(kv) == 1:
                # Identify canonical unit representative congruent to z mod c_n5
                for u in ((-1, 0), (0, 1), (0, -1), (1, 0)):
                    dr, di = z[0] - u[0], z[1] - u[1]
                    if (dr * c_n5[0] + di * c_n5[1]) % 5 == 0 and (di * c_n5[0] - dr * c_n5[1]) % 5 == 0:
                        max_classes.add(u)
        require(inv_cnt == 4, f"Expected 4 invertible classes at {c_n5}, got {inv_cnt}")
        require(max_classes == exp_max, f"Norm-5 maximizers at {c_n5}: got {max_classes}, expected {exp_max}")

    # 4. Independently sweep all 13 sporadic moduli via centered fundamental square
    catalog = cert["finite_census"]["sporadic_moduli_catalog"]
    require(len(catalog) == 13, "sporadic catalog length != 13")
    # The Lean definition is a literal list of signed triples in census order.
    # Check the data here. The kernel audit separately pins the definition.
    source = PAPER20_DIR.joinpath("lean", "Paper20", "SharpRows.lean").read_text(encoding="utf-8")
    decl = "def sporadicRows : List (GInt × GInt × ℤ) :="
    require(source.count(decl) == 1, "Missing or ambiguous Lean sporadicRows definition")
    rows = ast.literal_eval(source.split(decl)[1].split("end Paper20")[0].strip())
    expected_rows = [
        (tuple(entry["c"]), tuple(item["k"]), item["K"])
        for entry in catalog for item in entry["extra_maximizers"]
    ]
    require(len(rows) == 36 and rows == expected_rows, "Signed Lean rows disagree with the census")
    for entry in catalog:
        r, s = entry["c"]
        nc = r * r + s * s
        require(nc == entry["norm"] and _indep_phi(r, s) == (1, 0), f"Bad sporadic entry {entry}")
        M = _indep_M(r, s)
        require(M == entry["M"], f"Bad M at {entry['c']}")
        obs_in5 = set()
        obs_extra = []
        for z in _indep_centered_square_residues(r, s):
            kv = indep.eval_k_plus_full_matrix(z, (r, s))
            if kv is None:
                continue
            require(abs(kv) <= M, f"Indep sporadic violation at {entry['c']}")
            if abs(kv) == M:
                tags = _indep_s5_tags(z, (r, s))
                if tags:
                    obs_in5.update(tags)
                else:
                    obs_extra.append((z, kv))
        require(sorted(obs_in5) == entry["in_S5_maximizer_tags"], f"Indep in_S5 mismatch at {entry['c']}")
        # Match every archived extra maximizer modulo c (independent of representative choice!)
        arch_extra = entry["extra_maximizers"]
        require(len(obs_extra) == len(arch_extra), f"Indep extra count mismatch at {entry['c']}")
        for item in arch_extra:
            kx, ky = item["k"]
            exp_K = item["K"]
            matched = False
            for (zx, zy), kv in obs_extra:
                dr, di = zx - kx, zy - ky
                if (dr * r + di * s) % nc == 0 and (di * r - dr * s) % nc == 0:
                    require(kv == exp_K, f"Indep K sign mismatch at {entry['c']}, k={item['k']}")
                    matched = True
                    break
            require(matched, f"Indep extra maximizer missing for {entry['c']}, k={item['k']}")

    # 5. Independently verify second-tier witness c = 37 and complete 4-way tie at c = 101
    #    (M(101) = 25 attained by {i, -i, (2i)^{-1} ≡ 50i, (-2i)^{-1} ≡ -50i}).
    require(indep.eval_k_plus_full_matrix((1, 2), (37, 0)) == 8, "Indep witness c=37 != 8")
    for k_101, exp_101 in (((0, 1), 25), ((0, -1), -25), ((0, 50), 25), ((0, -50), -25)):
        require(indep.eval_k_plus_full_matrix(k_101, (101, 0)) == exp_101, f"Indep c=101 mismatch at {k_101}")

    # 6. Independently sweep ALL 9 primary boundary moduli of norm EXACTLY 4225 (25,536 classes)
    #    just beyond the independent census.
    boundary_moduli = []
    for r in range(-65, 66):
        s2 = 4225 - r * r
        if s2 < 0:
            continue
        sr = isqrt(s2)
        if sr * sr != s2:
            continue
        for s in ({sr, -sr}):
            if _indep_phi(r, s) == (1, 0):
                boundary_moduli.append((r, s))
    require(len(boundary_moduli) == 9, f"Expected 9 primary moduli of norm 4225, got {len(boundary_moduli)}")
    boundary_classes = 0
    for r, s in boundary_moduli:
        M = _indep_M(r, s)
        pred_geom = _indep_table1_predicted(r, s)
        obs_in5 = set()
        for z in _indep_centered_square_residues(r, s):
            kv = indep.eval_k_plus_full_matrix(z, (r, s))
            if kv is None:
                continue
            boundary_classes += 1
            require(abs(kv) <= M, f"Boundary N=4225 violation at ({r},{s}), z={z}")
            if abs(kv) == M:
                tags = _indep_s5_tags(z, (r, s))
                require(len(tags) == 1, f"Boundary N=4225 maximizer outside S_5 at ({r},{s}), z={z}")
                obs_in5.add(tags[0])
        obs_tuple = tuple(t for t in ("-1", "i", "-i", "(2i)^-1", "(-2i)^-1") if t in obs_in5)
        require(
            obs_tuple == pred_geom,
            f"Boundary N=4225 Table 1 regime mismatch at ({r},{s}): {obs_tuple} != {pred_geom}",
        )
    require(boundary_classes == 25536, f"Expected 25,536 coprime classes at N=4225, got {boundary_classes}")


def verify_zero_assert_and_float_ast() -> None:
    """Automatically verify via Python AST that Paper 20's Python scripts contain zero
    `ast.Assert` nodes, zero `ast.Div` (`/` or `/=`) operators, zero floating-point
    `ast.Constant` literals, and zero `"float"` references in `ast.Name`, `ast.Attribute`,
    `ast.alias`, `ast.keyword`, or `ast.MatchClass.kwd_attrs`."""
    for rel in ("src/certify_paper20.py", "verify_paper20.py", "verify_directional.py", "verify_multiples.py", "verify_profiles.py", "verify_edge.py"):
        fpath = PAPER20_DIR.joinpath(rel)
        tree = ast.parse(fpath.read_text(encoding="utf-8"), filename=str(fpath))
        for node in ast.walk(tree):
            require(
                not isinstance(node, ast.Assert),
                f"Prohibited assert statement in {rel}:{getattr(node, 'lineno', '?')}",
            )
            require(
                not isinstance(node, ast.Div),
                f"Prohibited true-division '/' operator in {rel}",
            )
            if isinstance(node, ast.Constant):
                require(
                    type(node.value).__name__ != "float",
                    f"Prohibited floating-point literal in {rel}:{getattr(node, 'lineno', '?')}",
                )
            if isinstance(node, ast.Name):
                require(
                    node.id != "float",
                    f"Prohibited float identifier in {rel}:{getattr(node, 'lineno', '?')}",
                )
            if isinstance(node, ast.Attribute):
                require(
                    node.attr != "float",
                    f"Prohibited float attribute reference in {rel}:{getattr(node, 'lineno', '?')}",
                )
            if isinstance(node, ast.alias):
                require(
                    node.name != "float" and node.asname != "float",
                    f"Prohibited float import alias in {rel}",
                )
            if isinstance(node, ast.keyword):
                require(
                    node.arg != "float",
                    f"Prohibited float keyword argument in {rel}",
                )
            if isinstance(node, ast.MatchClass):
                require(
                    "float" not in node.kwd_attrs,
                    f"Prohibited float pattern-match attribute in {rel}:{getattr(node, 'lineno', '?')}",
                )


def verify_pure_repo() -> None:
    verify_zero_assert_and_float_ast()
    cert_path = PAPER20_DIR.joinpath("results", "paper20_certificates.json")
    require(cert_path.is_file(), f"Missing certificate file: {cert_path}")
    raw = cert_path.read_bytes()
    actual_sha = hashlib.sha256(raw).hexdigest()
    require(
        actual_sha == EXPECTED_CERT_SHA256,
        f"SHA-256 mismatch for paper20_certificates.json: got {actual_sha}, expected {EXPECTED_CERT_SHA256}",
    )
    cert = json.loads(raw.decode("utf-8"))
    require(cert.get("schema_version") == "paper20_v1", "Unexpected schema_version")

    # Unconditionally authenticate both upstream Paper 07 Lean sources (SHA-256 + lexical parser)
    paper07_lean = PAPER20_DIR.parent.joinpath("07-modular-curve-reciprocity-tower", "lean")
    require(
        paper07_lean.is_dir(),
        f"Missing required upstream Paper 07 Lean directory: {paper07_lean}",
    )
    require(cross_check_paper07_tables(paper07_lean), "Paper 07 table cross-check failed")

    # 1. Deterministic replay of primary 384-state cocycle engine & archived summary fields
    eng = build_cocycle_engine()
    c384 = cert["cocycle_384_state"]
    require(c384["group_order"] == 384, "group_order != 384")
    require(c384["distinct_first_columns"] == 48, "distinct_first_columns != 48")
    require(c384["distinct_state_orbits"] == 48, "distinct_state_orbits != 48")
    require(c384["odd_odd_first_columns_count"] == 16, "odd_odd_first_columns_count != 16")
    require(c384["four_s_g_distribution"] == {"-1": 64, "0": 256, "1": 64}, "s_g dist mismatch")
    require(c384["left_symmetry_plus_elements"] == eng["left_plus"], "left_plus mismatch")
    require(c384["left_symmetry_minus_elements"] == eng["left_minus"], "left_minus mismatch")

    # 2. Deterministic replay of all 296,448 base-case triples in 1 <= N(c) <= 20
    base_live = certify_base_case_1_to_20(eng)
    require(
        base_live == cert["normalized_remainder_base_case"],
        "Live base-case 1 <= N(c) <= 20 certificate disagrees with archived JSON",
    )

    # 3. Verify archived census & summary invariants
    require(cert["closed_forms_12_classes"]["mismatches"] == 0, "Archived closed-form mismatches != 0")
    fc = cert["finite_census"]
    require(fc["benchmark_lt_2401"]["primary_moduli"] == 939, "benchmark moduli != 939")
    require(fc["benchmark_lt_2401"]["coprime_classes"] == 999128, "benchmark classes != 999128")
    require(fc["benchmark_lt_2401"]["violations"] == 0, "benchmark violations != 0")
    require(fc["full_lt_4225"]["primary_moduli"] == 1655, "full moduli != 1655")
    require(fc["full_lt_4225"]["coprime_classes"] == 3094160, "full classes != 3094160")
    require(fc["full_lt_4225"]["violations"] == 0, "full violations != 0")
    require(fc["full_lt_4225"]["non_attainments"] == 0, "full non_attainments != 0")
    require(fc["full_lt_4225"]["sporadic_moduli_count"] == 13, "sporadic count != 13")
    require(fc["full_lt_4225"]["max_sporadic_norm"] == 289, "max sporadic norm != 289")
    require(fc["full_lt_4225"]["regime_mismatches_gt_289"] == 0, "regime mismatches != 0")
    n_gt289 = fc["full_lt_4225"]["moduli_gt_289_checked"]
    require(n_gt289 == 1541, f"Expected 1541 moduli > 289, got {n_gt289}")
    require(sum(fc["regime_counts_289_lt_N_lt_4225"].values()) == n_gt289, "regime sum mismatch")
    require(sum(fc["multiplicity_counts_289_lt_N_lt_4225"].values()) == n_gt289, "mult sum mismatch")
    require(sum(fc["maximizer_subset_counts_289_lt_N_lt_4225"].values()) == n_gt289, "subset sum mismatch")
    w2 = fc["second_tier_gt_289"]["max_ratio_outside_S5_over_M"]
    require(w2["c"] == [37, 0] and w2["M"] == 9 and w2["max_outside_S5"] == 8, "Bad second-tier witness")
    require(Fraction(8, 9) == Fraction(w2["ratio_exact"]), "Witness ratio mismatch")

    # 4. Run genuinely independent second implementation across all 384 states, 12 closed forms,
    #    norm-5 edge cases, all 13 sporadic moduli, witness c=37, and all 9 norm-4225 boundary moduli
    run_independent_cross_checks(eng, cert)

    print(
        "PURE-REPO PASS: SHA-256 authenticated, 296,448 base-case triples replayed, and independent "
        "second implementation verified all 384 states, 12 closed forms (N <= 300), norm-5 edge cases, "
        "36 signed Lean rows on 13 moduli, witness c=37, and all 9 boundary moduli of norm 4225 (25,536 classes)."
    )


def verify_full() -> None:
    paper07_lean = PAPER20_DIR.parent.joinpath("07-modular-curve-reciprocity-tower", "lean")
    certs = build_certificates(paper07_lean)
    payload = serialize_certificates(certs).encode("utf-8")
    rebuilt_sha = hashlib.sha256(payload).hexdigest()
    require(
        rebuilt_sha == EXPECTED_CERT_SHA256,
        f"Full rebuild SHA-256 mismatch: got {rebuilt_sha}, expected {EXPECTED_CERT_SHA256}",
    )
    cert_path = PAPER20_DIR.joinpath("results", "paper20_certificates.json")
    require(cert_path.read_bytes() == payload, "Full rebuild bytes differ from archived JSON")
    print(
        f"FULL BUILD PASS: Deterministically rebuilt all 296,448 base-case triples and all 3,094,160 "
        f"coprime classes, sharp equality cases and tail maxima through cutoff 3249 (1,655 primary moduli in 5 <= N(c) < 4225; direct Table 1 geometric-regime "
        f"checks passed on all 1,541 moduli > 289); bit-identical SHA-256 = {rebuilt_sha}."
    )


def main() -> None:
    parser = argparse.ArgumentParser(description="Verify Paper 20 certificates.")
    parser.add_argument(
        "--full",
        action="store_true",
        help="Additionally perform deterministic full rebuild of all 3,094,160 classes and verify bit-identity.",
    )
    args = parser.parse_args()
    verify_pure_repo()
    if args.full:
        verify_full()


if __name__ == "__main__":
    main()
