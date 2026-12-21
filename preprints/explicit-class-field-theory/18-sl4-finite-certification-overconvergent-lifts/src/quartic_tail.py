"""Recover the degree-12 moments of 3*Phi_infinity for Paper 18.

The mod-3 calculation uses Paper 17's M=12 certificate alone. Pass
--operator with the prepared transfer file to check it independently.
Add --mod9 for the second digit. We verify the SHA-256 digest of each
input before loading it.

Let I=(x_i^3-x_i : i=1,2,3) in the integral Tate algebra. Each
contracting branch takes I into 3 times this algebra. The incoming
distribution has valuation at least -1 and the transfer coefficient
has valuation at least -1. Thus 3*Phi_infinity annihilates I^2 mod 3.

For b_i = x_i^3-x_i this gives the recurrences from b_i*b_j, including
the case i=j. They always reduce total degree >=10 since the remaining
monomials have at most one exponent greater than 2, and that exponent
is at most 5. We check all relations already visible below cutoff 12.

Modulo 9, the analogous bound is I^3. Reduction leaves six monomials
of degree 12, the permutations of (8,2,2) and (5,5,2). We evaluate
the operator on quadratic jets at the 27 residue points to recover
all 91 columns and verify every archived moment below degree 12.
"""
from __future__ import annotations

import hashlib
import io
from math import comb
from pathlib import Path

import numpy as np


PAPERS = Path(__file__).resolve().parents[2]
P17 = PAPERS / "17-sl4-overconvergent-quartic-class-fields"
CERT = P17 / "results" / "Phi_M12_cert.npz"
CERT_SHA = "de49f3bb623cad8da9f47711dcc66b9171a5d9d61250ea20b2c596bba31134ef"


def _checked_bytes(path, expected):
    data = Path(path).read_bytes()
    if hashlib.sha256(data).hexdigest() != expected:
        raise ValueError(f"SHA-256 mismatch in {path}")
    return data


def monomials(degree):
    """Degree block in Paper 17's published order."""
    return [(i, j, degree - i - j) for i in range(degree + 1)
            for j in range(degree - i + 1)]


def _reductions(a):
    for i in range(3):
        for j in range(i, 3):
            if a[i] < (6 if i == j else 3) or a[j] < 3:
                continue
            def lower(*indices):
                b = list(a)
                for k in indices:
                    b[k] -= 2
                return tuple(b)
            yield lower(i), lower(j), lower(i, j)


def _scaled_phi(certificate):
    with np.load(io.BytesIO(_checked_bytes(certificate, CERT_SHA)), allow_pickle=False) as f:
        phi = f["Phi"]
        if (phi.shape != (2726, 364) or int(f["sh_tot"]) != 4 or
                int(f["M_deg"]) != 12 or np.any(phi % 27)):
            raise ValueError("Invalid M=12 certificate")
    return phi


def moments_mod3(degree=12, certificate=CERT):
    """Return all 3*Phi mod 3 up to and including degree, as uint8."""
    if not isinstance(degree, int) or degree < 0:
        raise ValueError("Expected a nonnegative integer degree")
    low = (_scaled_phi(certificate) // 27 % 3).astype(np.int8)
    moments = {}
    for d in range(max(degree, 11) + 1):
        for a in monomials(d):
            value = low[:, len(moments)] if d < 12 else None
            for b, c, e in _reductions(a):
                reduced = (moments[b] + moments[c] - moments[e]) % 3
                if value is not None and not np.array_equal(reduced, value):
                    raise ArithmeticError(f"Inconsistent first-order reduction at {a}")
                value = reduced
            if value is None:
                raise ArithmeticError(f"Missing reduction at {a}")
            moments[a] = value
    return np.column_stack([v for a, v in moments.items() if sum(a) <= degree]).astype(np.uint8)


def degree12_mod3(certificate=CERT):
    """Return 3*Phi mod 3 on all 2,726 orbits and 91 degree-12 moments."""
    return moments_mod3(12, certificate)[:, 364:].copy()


PREP_SHA = "26cf6ab64886c0d3885f87a31a9b57377a9b41124e06b5dee6ef35d36024e2d1"


def _linear(chart):
    """Jacobian of a chart at 0 modulo 3 for a noncontracting stage."""
    m = (chart % 3).astype(np.int32).reshape(-1, 4, 4)
    if np.any(m[:, 0, 0] == 0) or np.any(m[:, 0, 1:]):
        raise ValueError("Invalid unit chart")
    # Every nonzero element of F_3 is its own inverse.
    return m[:, 1:, 1:] * m[:, :1, :1] % 3


def _terms(prep, phi):
    """One mass/3 and three tangent coefficients for every outer branch."""
    # The storage order of coordinates in degree 1 is z3,z2,z1.
    low = (phi[:, [0, 3, 2, 1]] // 27 % 9).astype(np.int32)
    state = low[prep["st_col_oid"]]
    if np.any(state[:, 0] % 3):
        raise ValueError("Nonintegral mass in the unscaled distribution")
    state[:, 0] //= 3
    state[:, 1:] = np.einsum("tij,tj->ti", _linear(prep["st_mats16"]), state[:, 1:])
    state = (state * prep["st_sgn"][:, None]) % 3

    # Apply transfer. Since the final chart contracts by 3, only masses
    # divided by 3 and linear moments mod 3 are needed before this chart.
    return _transfer(prep, state, _linear(prep["tau_delta_m16"]), 3)


def _transfer(prep, state, beta, modulus):
    """Apply the weighted middle charts to the orbit states."""
    weight = (prep["tau_cmod"] % modulus).astype(np.int32)
    ui = prep["u_lut_idx"]
    lam = (prep["u_lut_lam"] % modulus).astype(np.int32)
    result = np.empty((len(prep["slot_oids"]), state.shape[1]), dtype=np.int32)
    for slot in range(prep["n_slots"]):
        out = slice(*prep["slot_oid_ptr"][slot:slot+2])
        r0, r1 = prep["slot_gr_r0"][out], prep["slot_gr_r1"][out]
        lo, hi = prep["tau_ptr"][slot:slot+2]
        result[out] = 0
        for start in range(lo, hi, 4096):
            rows = slice(start, min(start + 4096, hi))
            gt = prep["tau_gt_rows"][rows]
            lut = np.zeros((len(gt), 16), dtype=np.uint8)
            for i in range(4):
                k = 1 << i
                lut[:, k:2*k] = lut[:, :k] ^ gt[:, i:i+1]
            key = (lut[:, r0] << 4) | lut[:, r1]
            index = ui[key]
            if np.any(index < 0):
                raise ValueError("Invalid state index")
            index = (index*40 + prep["tau_wt"][rows, None])*4 + prep["tau_oit"][rows, None]
            v = state[index] * (lam[key] * weight[rows, None] % modulus)[:, :, None]
            if modulus == 3:
                # The mass is unchanged by each chart.
                result[out, 0] += v[:, :, 0].sum(axis=0, dtype=np.int32)
                result[out, 1:] += np.einsum("tij,tbj->bi", beta[rows], v[:, :, 1:])
            else:
                # At most 49,362 summands per slot, each at most 10*8^3.
                result[out] += np.einsum("tij,tjb->bi", beta[rows], v.swapaxes(1, 2).copy())
    return ((result % modulus) *
            (prep["slot_orb_scale"][:, None] % modulus).astype(np.int32)) % modulus


def _basis(degree):
    """Values and three first partials of all monomials at F_3^3."""
    f = np.zeros((27, 4, sum(len(monomials(d)) for d in range(degree+1))), dtype=np.int32)
    points = np.array(list(np.ndindex(3, 3, 3)), dtype=np.int32)
    def power(k):
        return np.prod(points**np.where(k == 0, 0, 2-k % 2), axis=1) % 3
    for col, a in enumerate(a for d in range(degree+1) for a in monomials(d)):
        f[:, 0, col] = power(np.array(a))
        for i in range(3):
            if a[i] % 3:
                b = np.array(a)
                b[i] -= 1
                f[:, i+1, col] = (a[i] % 3)*power(b) % 3
    return f


def operator_mod3(prep_path, degree=12, certificate=CERT):
    """Independent check via the 27-branch transfer, using degrees 0 and 1 only.

    The output is (3*U)(3*Phi) divided by 3, reduced modulo 3.
    Input charts and middle charts have unit corner and denominator
    constant mod 3. Their action on (mass/3 mod 3, linear mod 3) is
    block diagonal. In the contracting outer chart we need the constant
    and the Jacobian divided by 3, since all higher terms vanish mod 9.
    """
    import pickle
    prep = pickle.loads(_checked_bytes(prep_path, PREP_SHA))
    phi = _scaled_phi(certificate)
    data = _terms(prep, phi)
    m = (prep["slot_outer_m16"] % 9).astype(np.int32).reshape(-1, 4, 4)
    if np.any(m[:, 0, 0] % 3 == 0) or np.any(m[:, :, 1:] % 3):
        raise ValueError("Invalid contracting chart")
    inv = m[:, 0, 0] % 3
    point = m[:, 1:, 0] * inv[:, None] % 3
    jac = (m[:, 1:, 1:] // 3 - point[:, :, None] * (m[:, :1, 1:] // 3))
    jac = jac * inv[:, None, None] % 3
    data[:, 1:] = np.einsum("tij,tj->ti", jac, data[:, 1:]) % 3
    jets = np.zeros((2726, 27, 4), dtype=np.int32)
    np.add.at(jets, (prep["slot_oids"], point @ [9, 3, 1]), data)
    return (np.einsum("opj,pjk->ok", jets % 3, _basis(degree)) % 3).astype(np.uint8)


_PAIRS = [(i, j) for i in range(3) for j in range(i, 3)]


def _chart_parts(chart, modulus):
    """Write a chart as a + D z/(1 + b z), with b divisible by 3."""
    m = (chart % modulus).astype(np.int32).reshape(-1, 4, 4)
    if np.any(m[:, 0, 0] % 3 == 0) or np.any(m[:, 0, 1:] % 3):
        raise ValueError("Invalid unit chart")
    inverses = np.array([pow(i, -1, modulus) if i % 3 else 0 for i in range(modulus)],
                        dtype=np.int32)
    m = m * inverses[m[:, :1, :1]] % modulus
    a = m[:, 1:, 0]
    b = m[:, 0, 1:]
    D = (m[:, 1:, 1:] - a[:, :, None] * b[:, None, :]) % modulus
    return a, b, D


def _quadratic(chart):
    """Push (mass/3 mod 9, first moments mod 9, second moments mod 3).

    The Taylor series a + Dz - Dz(bz) suffices mod 9. Mod 3, products
    of coordinates use only a + Dz, and the mass vanishes.
    """
    a, b, D = _chart_parts(chart, 9)
    H = np.zeros((len(a), 10, 10), dtype=np.int32)
    H[:, 0, 0] = 1
    H[:, 1:4, 0] = 3*a
    H[:, 1:4, 1:4] = D
    for k, (i, j) in enumerate(_PAIRS, 4):
        H[:, 1:4, k] = -D[:, :, i] * b[:, j, None]
        if i != j:
            H[:, 1:4, k] -= D[:, :, j] * b[:, i, None]
        H[:, k, 1:4] = a[:, i, None] * D[:, j, :] + a[:, j, None] * D[:, i, :]
        for l, (u, v) in enumerate(_PAIRS, 4):
            H[:, k, l] = D[:, i, u] * D[:, j, v]
            if u != v:
                H[:, k, l] += D[:, i, v] * D[:, j, u]
    H[:, :4] %= 9
    H[:, 4:] %= 3
    return H


def _basis_mod9(degree):
    """Taylor coefficients through order two at the 27 integral representatives."""
    powers = [a for d in range(degree+1) for a in monomials(d)]
    points = np.array(list(np.ndindex(3, 3, 3)), dtype=np.int32)
    # At 1, 2 the exponent has period six. Preserve exponent zero at 0.
    values = {a: np.prod(points**[1+(k-1) % 6 if k else 0 for k in a], axis=1) % 9
              for a in powers}
    diffs = [(0, 0, 0)] + monomials(1)[::-1] + monomials(2)[::-1]
    result = np.zeros((27, 10, len(powers)), dtype=np.int32)
    for col, a in enumerate(powers):
        for row, b in enumerate(diffs):
            r = tuple(i-j for i, j in zip(a, b))
            if min(r) >= 0:
                coeff = comb(a[0], b[0])*comb(a[1], b[1])*comb(a[2], b[2])
                result[:, row, col] = values[r] * (coeff % 9) % 9
    return result


def _outer_mod9(prep, data):
    """Accumulate the 27 quadratic jets of the output after division by 3."""
    a, b, D = _chart_parts(prep["slot_outer_m16"], 27)
    if np.any(D % 3):
        raise ValueError("Invalid contracting chart")
    J = D // 3
    mass = data[:, 0]
    lin = data[:, 1:4]
    quad = data[:, [[4, 5, 6], [5, 7, 8], [6, 8, 9]]] % 3
    # y = a + 3Jz/(1+bz). Pair the Taylor coefficients of f around a
    # with (3*mass, lin, quad), then divide by 3.
    ell = np.einsum("tij,tj->ti", J, lin - np.einsum("tij,tj->ti", quad, b)) % 9
    q = J @ quad @ J.swapaxes(1, 2) % 3

    # Shift to A = a mod 3, a = A + 3e. The extra second moment is
    # 3(e ell^T + ell e^T). The mass contributes 9ee^T, zero mod 9.
    A = a % 3
    e = (a % 9) // 3
    cross = e[:, :, None] * ell[:, None, :]
    q += cross + cross.swapaxes(1, 2)
    data[:, 1:4] = (ell + 3*e*mass[:, None]) % 9
    for k, (i, j) in enumerate(_PAIRS, 4):
        data[:, k] = 3*q[:, i, j] % 9
    jets = np.zeros((2726, 27, 10), dtype=np.int32)
    np.add.at(jets, (prep["slot_oids"], A @ [9, 3, 1]), data)
    return jets % 9


def operator_mod9(prep_path, degree=12, certificate=CERT):
    """Return all 3*Phi mod 9 through degree inclusive, in M=12 order.

    If mu = 3*Phi, use mu = (3*U)mu / 3. The final chart contracts
    by 3, so only mass/3 mod 9, first moments mod 9 and second moments
    mod 3 are needed before that chart. Check every retained moment
    of degrees 0 to 11 and verify the full reduction mod 3.
    """
    import pickle
    if not isinstance(degree, int) or degree < 0:
        raise ValueError("Expected a nonnegative integer degree")
    prep = pickle.loads(_checked_bytes(prep_path, PREP_SHA))
    phi = _scaled_phi(certificate)
    low = (phi[:, [0, 3, 2, 1, 9, 8, 7, 6, 5, 4]] // 27 % 27).astype(np.int32)
    if np.any(low[:, 0] % 3):
        raise ValueError("Nonintegral mass in the unscaled distribution")
    low[:, 0] //= 3
    state = np.einsum("tij,tj->ti", _quadratic(prep["st_mats16"]), low[prep["st_col_oid"]])
    state = state * prep["st_sgn"][:, None] % 9
    data = _transfer(prep, state, _quadratic(prep["tau_delta_m16"]), 9)
    jets = _outer_mod9(prep, data)
    basis = _basis_mod9(max(degree, 11))
    result = (np.einsum("opj,pjk->ok", jets, basis) % 9).astype(np.uint8)
    if not np.array_equal(result[:, :364], phi // 27 % 9):
        raise ArithmeticError("Quadratic transfer disagrees with M=12 archive")
    if not np.array_equal(result % 3, moments_mod3(max(degree, 11), certificate)):
        raise ArithmeticError("Quadratic transfer disagrees with linear reductions")
    return result[:, :comb(degree+3, 3)]


def degree12_mod9(prep_path, certificate=CERT):
    """Return 3*Phi mod 9 on all 2,726 orbits and 91 degree-12 moments."""
    return operator_mod9(prep_path, 12, certificate)[:, 364:].copy()


def main():
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--operator", type=Path, help="path to sl4_p3_112_prep_v1.pkl")
    parser.add_argument("--mod9", action="store_true", help="use quadratic jets (requires --operator)")
    parser.add_argument("--out", type=Path, help="write the degree-12 block as .npy")
    args = parser.parse_args()
    if args.mod9:
        if not args.operator:
            parser.error("--mod9 requires --operator")
        moments = operator_mod9(args.operator)
        print("Transfer agrees with the archive through degree 11 and reductions mod 3 through 12")
    else:
        moments = moments_mod3()
    block = moments[:, 364:].copy()
    print("degree 12", block.shape, "counts", np.bincount(block.ravel()).tolist(),
          "sha256", hashlib.sha256(block.tobytes()).hexdigest())
    if args.operator and not args.mod9:
        other = operator_mod3(args.operator)
        if not np.array_equal(other, moments):
            raise ArithmeticError(f"Transfer mismatch on {np.count_nonzero(other != moments)} entries")
        print(f"Transfer agrees in all {moments.size} entries, degrees 0 to 12")
    if args.out:
        np.save(args.out, block, allow_pickle=False)


if __name__ == "__main__":
    main()

