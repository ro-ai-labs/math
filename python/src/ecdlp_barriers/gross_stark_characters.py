"""Finite residue corrections for the norm in Paper 10.

The central factor on Gamma_0(2) is computed from all p+1 charts. Its
restriction differs from the original correction on Gamma_0(2p) by a
character. All computations here take place in the prime field.
"""
from __future__ import annotations

from .overconvergent_eisenstein_gs import (
    Mat2, _check, mat_inv, mat_mul, phi_dd_ell2,
)

I = ((1, 0), (0, 1))
E = ((1, -1), (2, -1))
T = ((1, 1), (0, 1))
J = ((-1, 0), (0, 1))
# Farey generators in the order used in Paper 09. Lower-case i means T^{-1}.
WORDS = {
    3: ("t", "eieie", "eiiie"),
    5: ("t", "eiieiie", "eiiiiie", "eteie", "eiete"),
    7: ("t", "eiieie", "eiettteie", "eieteteie", "eieiie"),
}


def _charts(p: int, x: Mat2) -> list[tuple[int, Mat2]]:
    charts = [((1, b), (0, p)) for b in range(p)] + [((p, -(p+1)//2), (2*p, -p))]
    result = []
    for a in charts:
        (u, v), (s, t) = mat_mul(a, x)
        # Match the row line of A_i x modulo p to that of A_j.
        j = v * pow(u, -1, p) % p if u % p else p
        (m, n), (r, l) = charts[j]
        y = mat_mul(((u, v), (s, t)), ((l, -n), (-r, m)))
        _check(all(z % p == 0 for row in y for z in row), "Nonintegral transport")
        d = tuple(tuple(z//p for z in row) for row in y)
        _check(d[1][0] % (2*p) == 0, "Invalid level in chart transport")
        result.append((j, d))
    _check(sorted(j for j, _ in result) == list(range(p+1)), "Invalid chart permutation")
    return result


def _factor(p: int, x: Mat2, y: Mat2) -> int:
    result = 1
    right = _charts(p, y)
    for j, d in _charts(p, x):
        result = result * pow(right[j][1][0][0], phi_dd_ell2(p, d), p) % p
    return result


def certify_character(coc) -> dict:
    """Derive the character from E, T and check inversion on every generator."""
    p = coc.p
    e = 4 if p == 5 else 1
    _check((e**2 - _factor(p, E, E)**2) % p == 0, "E^2 relation failed")
    letters = {"e": (E, e), "t": (T, 1), "i": (mat_inv(T), _factor(p, T, mat_inv(T))**2)}
    values = {}
    for name, word in zip(coc.gen_names, WORDS[p], strict=True):
        x, v = I, 1
        for letter in word:
            y, u = letters[letter]
            v = v * u * pow(_factor(p, x, y), -2, p) % p
            x = mat_mul(x, y)
        g = coc.gen_mat[name]
        _check(x in (g, tuple(tuple(-a for a in row) for row in g)), "Wrong Farey word")
        values[name] = v
    expected = [1, 2, 4, 1, 4] if p == 7 else [1]*len(coc.gen_names)
    _check(list(values.values()) == expected, "Unexpected norm correction")
    for name in coc.gen_names:
        h = mat_mul(J, mat_mul(coc.gen_mat[name], J))
        v = character(coc, values, h, 1)
        _check(values[name]*v*pow(coc.eval_teichmuller_cochain(h, p), -2, p) % p == 1,
               "Character is incompatible with the infinite sign")
    return {"theta_E": e, "theta_T": 1, "zeta_E_E": _factor(p, E, E), "generators": values}


def character(coc, values: dict[str, int], h: Mat2, prec: int) -> int:
    """Teichmuller lift of the norm correction on a stabilizer."""
    if coc.p != 7:
        return 1
    val = 1
    for tok in coc.factor_word(h):
        value = pow(values[tok[:-1]], -1, 7) if tok.endswith("i") else values[tok]
        val = val * value % 7
    return pow(val, 7**(prec-1), 7**prec)
