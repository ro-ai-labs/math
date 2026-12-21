"""Signed local tests for the seventeen algebraic candidates of Paper 08.

We compare both coordinates with a specified Hensel lift. Finite congruences
prove local subgroup information and bounded-height uniqueness. They do not
establish an identity between the algebraic point and the Darmon integral.
"""
from __future__ import annotations

from math import gcd, isqrt

from .overconvergent_sczech import (
    CERTIFIED_STARK_HEEGNER_CATALOG,
    padic_val,
)


# At n=18 (p=7), n=16 (p=11), a multiplier k specifies the centered
# vector k*(1,x,...,x^d) modulo p^n. These witnesses can be found with
# LLL, but checking them needs only small determinants and inequalities.
_MULTIPLIERS = {
    (7, 33): (11,),
    (7, 321): (-33781015832, -27922606061, 4576684596),
    (7, 377): (-36505115, 1229264886),
    (7, 465): (-845,),
    (7, 545): (93906872, -613172345),
    (7, 745): (3090205824, -5748611648),
    (11, 205): (-755143923, -1058211281),
    (11, 305): (-3006021699, 1708978138),
    (11, 316): (-98703797041, 485717695120, -570069940191),
    (11, 321): (21035116648, 410016114012, -720849524185),
    (11, 469): (240297980728, -386969911618, 1642185575821),
    (11, 545): (-800913725, -5723042592),
    (11, 568): (95229920670, 585062783717, -100952946844),
    (11, 776): (-135058373, 81853481),
    (11, 777): (114616352, 903405197),
    (11, 876): (66437784, -309731161),
    (11, 897): (-108309293, -877387458),
}


def _det(rows):
    if not rows:
        return 1
    return sum((-1)**j * a * _det([r[:j] + r[j+1:] for r in rows[1:]])
               for j, a in enumerate(rows[0]))


def _check_bound(p, D, x, f):
    """Certify uniqueness up to scalar among polynomials of bounded height."""
    m = p**{7: 18, 11: 16}[p]
    ks = _MULTIPLIERS[p, D]
    d = len(f) - 1
    assert len(ks) == d and gcd(*f) == 1 and f[0] > 0
    vectors = []
    for k in ks:
        v = [(k*pow(x, j, m) + m//2) % m - m//2 for j in range(d+1)]
        assert sum(a*b for a, b in zip(v, reversed(f))) == 0
        vectors.append(v)
    # First d columns suffice since the leading coefficient of f is nonzero.
    assert _det([v[:-1] for v in vectors]) != 0
    limit = (m-1) // max(sum(map(abs, v)) for v in vectors)
    assert limit >= 2*max(map(abs, f))
    return {"modulus": m, "multipliers": list(ks), "height_limit": limit}


def _value_and_derivative(f, x):
    value = deriv = 0
    for a in f:
        deriv = deriv*x + value
        value = value*x + a
    return value, deriv


def _simple_root(f, residue, p, modulus):
    """Lift only from the selected residue, independently of other digits."""
    x = residue % p
    assert _value_and_derivative(f, x)[0] % p == 0
    m = p
    while m < modulus:
        m = min(m*m, modulus)
        v, dv = _value_and_derivative(f, x)
        x = (x - v*pow(dv, -1, m)) % m
    assert _value_and_derivative(f, x)[0] % modulus == 0
    return x


def certify_signed_chart(oc, tate, Kq, row, J_val):
    """Verify the Hensel signs, local closure index and uniqueness witnesses."""
    if not __debug__:
        raise RuntimeError("Run without -O to enable arithmetic checks")
    p, D, f = row["p"], row["D"], row["f"]
    n, m, d0 = Kq.prec, Kq.M, Kq.D
    assert oc.p == tate.p == Kq.p == p and oc.prec >= n and tate.prec >= n
    assert d0 == (D//4 if D % 4 == 0 else D)
    assert tate.u_iso % p == {7: 2, 11: 1}[p] and tate.e == {7: 3, 11: 5}[p]
    assert Kq.norm(J_val) == 1 and (J_val[0] % p, J_val[1] % p) != (1, 0)
    vx, xp, vy, yp, eff = tate.tate_point(Kq, J_val)
    assert vx == vy == xp[1] == 0 and eff == n
    x = xp[0]
    a1, a2, a3, a4, a6 = tate.weier
    assert (2*yp[0] + a1*x + a3) % m == 0
    b = 2*yp[1] % m
    r = padic_val(b, p)
    assert r == int((p, D) == (7, 745))
    # Lift x one extra digit when b is divisible by p. Then g(alpha)/p^(2r)
    # is known modulo p^(n-r), enough to Hensel-lift the unit part of b.
    alpha = _simple_root(f, x % p, p, m*p**r)
    assert alpha % m == x
    g = (a1*alpha + a3)**2 + 4*(alpha**3 + a2*alpha**2 + a4*alpha + a6)
    assert padic_val(g, p) == 2*r
    tag = (b//p**r) % p
    unit = _simple_root([d0, 0, -(g//p**(2*r))], tag, p, m//p**r)
    assert p**r * unit == b

    # For the norm-one torus, (order mod p, depth) determines the closure.
    h = next(i for i in range(1, p+2)
             if tuple(a % p for a in Kq.pow(J_val, i)) == (1, 0))
    assert (p+1) % h == 0
    delta = Kq.sub(Kq.pow(J_val, p+1), (1, 0))
    v = min(padic_val(a, p) for a in delta)
    assert v == 1 + int((p, D) in ((7, 377), (11, 305))) and v < n
    return {
        "J": list(J_val), "sqrt_radicand": d0,
        "x_mod_p": x % p, "b_mod_pn": b, "b_valuation": r, "b_unit_mod_p": tag,
        "residue_order": h, "depth": v, "closure_index": (p+1)//h * p**(v-1),
        "dual_certificate": _check_bound(p, D, x, f) if n >= {7: 18, 11: 16}[p] else None,
    }


def _gauss_cycles(D, forms):
    """Cover every reduced form with an explicitly related cycle."""
    root = isqrt(D)
    # |sqrt(D)-2|a|| < b < sqrt(D), tested with exact integer floors.
    reduced = set()
    for b in range(1, root+1):
        for a in range(-root, root+1):
            if not root-b < 2*abs(a) <= root+b or (b*b-D) % (4*a):
                continue
            c = (b*b-D)//(4*a)
            if gcd(a, b, c) == 1:
                reduced.add((a, b, c))

    indices = {}
    lengths = []
    for i, (chosen, _, initial, _) in enumerate(forms):
        a, b, c = initial
        # The selected admissible form is an S T^s translate in these cases.
        s = (chosen[1] + b)//(2*c)
        assert tuple(chosen) == (c, -b + 2*c*s, a - b*s + c*s*s)
        cur = initial
        length = 0
        while cur not in indices:
            assert cur in reduced
            indices[cur] = i
            a, b, c = cur
            s = ((root+b)//(2*abs(c))) * (1 if c > 0 else -1)
            cur = (c, -b + 2*c*s, a - b*s + c*s*s)
            length += 1
        assert length and cur == initial
        lengths.append(length)
    assert set(indices) == reduced
    return indices, lengths


def certify_class_symmetries(D, forms, J_list, Kq, row_J=None):
    """Check all six classes in each of the four level-eleven cubic fields."""
    if not __debug__:
        raise RuntimeError("Run without -O to enable arithmetic checks")
    assert D in (316, 321, 469, 568) and Kq.p == 11
    assert len(forms) == len(J_list) == 6 and all(Kq.norm(J) == 1 for J in J_list)
    cat = next(r for r in CERTIFIED_STARK_HEEGNER_CATALOG if r["p"] == 11 and r["D"] == D)
    assert tuple(forms[0][0]) == cat["form"]
    if row_J is not None:
        assert tuple(row_J) == J_list[0]
    indices, lengths = _gauss_cycles(D, forms)
    inversion, negation, signs = [], [], []
    for i, (_, _, (a, b, c), inverse_idx) in enumerate(forms):
        inv = indices[c, b, a]
        neg = indices[-c, b, -a]
        assert inv == inverse_idx
        assert Kq.mul(J_list[i], J_list[inv]) == (1, 0)
        assert J_list[i] == J_list[neg]
        if i == inv:
            assert J_list[i] == (1, 0)
            signs.append(0)
        elif J_list[i] == J_list[0]:
            signs.append(1)
        else:
            assert J_list[i] == Kq.conj(J_list[0])
            signs.append(-1)
        inversion.append(inv)
        negation.append(neg)
    assert signs == [1, -1, 1, -1, 0, 0]
    return {"reduced_cycle_lengths": lengths, "inversion": inversion,
            "negation": negation, "signs_relative_to_first": signs}
