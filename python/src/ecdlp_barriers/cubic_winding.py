"""Paper 07. Exact cubic-character winding ranks at p and 2p.

Use the index-three subgroup Delta of Gamma_0(N) where d is a cube
modulo p. For each upper-triangular representative with diagonal (a,d)
and (a,N)=1, the diamond factor multiplies the bottom row by a.
Project away the invariant part by 1-D, where D generates the diamonds.
Both cubic characters have the same weight-two Sturm bound at level N.
"""

from functools import lru_cache
from math import gcd

from flint import fmpz_mat


# Auxiliary good prime ell. In each case ell is a cube modulo p.
AUXILIARY = {103: 3, 163: 5, 199: 5}


def _symbols(level, p):
    """Primitive bottom rows modulo N up to multiplication by a unit cube."""
    exponent = (p - 1)//3
    units = [u for u in range(1, level) if gcd(u, level) == 1 and pow(u, exponent, p) == 1]
    if level - 1 not in units or AUXILIARY[p] not in units:
        raise ArithmeticError("Invalid sign or auxiliary prime")
    positions, rows = {}, []
    for c in range(level):
        for d in range(level):
            if (c, d) in positions or gcd(c, d, level) != 1:
                continue
            for u in units:
                positions[c*u % level, d*u % level] = len(rows)
            rows.append((c, d))
    expected = (3 if level == p else 9)*(p + 1)
    if len(rows) != expected or len(positions) != len(units)*len(rows):
        raise ArithmeticError("Cubic coset indexing failed")

    def index(c, d):
        return positions[c % level, d % level]

    return rows, index


def _cusps(level, rows, index):
    """Find the right T-orbits directly and check all cusp widths."""
    labels = [-1]*len(rows)
    count = 0
    for i, (c, _) in enumerate(rows):
        if labels[i] >= 0:
            continue
        j, width = i, 0
        while labels[j] < 0:
            labels[j] = count
            width += 1
            a, b = rows[j]
            j = index(a, a+b)
        if j != i or width != level//gcd(c, level):
            raise ArithmeticError("Incorrect cusp orbit")
        count += 1
    return labels, count


def _manin(level, p):
    """Relative plus presentation and boundary to the free group on cusps."""
    rows, index = _symbols(level, p)
    size = len(rows)
    labels, cusps = _cusps(level, rows, index)
    if cusps != (6 if level == p else 12):
        raise ArithmeticError("Incorrect number of cusps")

    # The cosets fixed by S or S T^{-1} give the elliptic-point counts.
    B = fmpz_mat(size, cusps)
    R = fmpz_mat(3*size, size)
    D = []
    e2 = e3 = 0
    for i, (c, d) in enumerate(rows):
        s = index(d, -c)
        t = index(d, -c-d)
        e2 += int(i == s)
        e3 += int(i == t)
        B[i, labels[i]] += 1
        B[i, labels[s]] -= 1
        # The odd lift p+2 gives the cubic generator at both levels.
        D.append(index((p+2)*c, (p+2)*d))
        for j in (0, 1, 2):
            R[3*i + j, i] = 1
        R[3*i, s] += 1
        R[3*i + 1, t] += 1
        R[3*i + 1, index(-c-d, c)] += 1
        R[3*i + 2, index(-c, d)] -= 1
    if e2 or e3 != (6 if level == p and p % 9 == 1 else 0):
        raise ArithmeticError("Incorrect elliptic-point counts")
    if not (R*B).is_zero() or B.rank() != cusps - 1:
        raise ArithmeticError("Cusp boundary failed")
    if any(D[i] == i or D[D[D[i]]] != i for i in range(size)):
        raise ArithmeticError("Diamond permutation failed")

    genus, rem = divmod(12 + size - 3*e2 - 4*e3 - 6*cusps, 12)
    dual, relative = R.nullspace()
    if rem or relative != genus + cusps - 1:
        raise ArithmeticError("Relative plus dimension disagrees with genus")
    dual = fmpz_mat([[dual[i, j] for j in range(relative)] for i in range(size)])
    if not (R*dual).is_zero() or dual.rank() != relative:
        raise ArithmeticError("Invalid Manin dual")
    return rows, index, D, B, dual, genus, e3


def cubic_rank(level):
    """Compute the combined rank for the two cubic characters over Q."""
    p = level if level % 2 else level//2
    if p not in AUXILIARY:
        raise ValueError("Expected p or 2p for p in {103, 163, 199}")
    ell = AUXILIARY[p]
    rows, index, D, B, dual, genus, e3 = _manin(level, p)
    size = len(rows)
    # The base has no elliptic points of order two. It has two of order
    # three at p and none at 2p. Each base cusp splits in three.
    base_e3 = 2 if level == p else 0
    base_genus, rem = divmod(12 + size//3 - 4*base_e3 - 6*(B.ncols()//3), 12)

    def difference_rank(matrix):
        return fmpz_mat([[matrix[i, j] - matrix[D[i], j] for j in range(matrix.ncols())]
                         for i in range(size)]).rank()

    target = difference_rank(dual) - difference_rank(B)
    if rem or target != genus - base_genus:
        raise ArithmeticError("Cubic absolute dimension disagrees with genera")

    @lru_cache(maxsize=None)
    def paths(d):
        total = [0]*size
        for a in range(d):
            b = d
            r, s, sign = 1, 0, 1
            while b:
                q, remainder = divmod(a, b)
                r, s = s, r + q*s
                total[index(sign*r, s)] += 1
                a, b, sign = b, remainder, -sign
        return total

    @lru_cache(maxsize=None)
    def winding(n):
        total = [0]*size
        for a in range(1, n + 1):
            if n % a or gcd(a, level) != 1:
                continue
            # A lift of the diamond <a> has bottom row (0,a) mod N.
            for i, coeff in enumerate(paths(n//a)):
                if coeff:
                    c, d = rows[i]
                    total[index(a*c, a*d)] += coeff
        return total

    # Sturm at Gamma_0(N) for each character separately. Equivalently
    # cube the form to get weight six with trivial character.
    bound = (size//3)//6
    projected = []
    for n in range(1, bound + 1):
        # T_ell T_n = T_(ell n) + ell T_(n/ell) since ell is a cube.
        correction = winding(n//ell) if n % ell == 0 else [0]*size
        filtered = [a - (ell + 1)*b + ell*c
                    for a, b, c in zip(winding(ell*n), winding(n), correction)]
        # Project by 1-D and D(1-D).
        first, second = [0]*size, [0]*size
        for i, x in enumerate(filtered):
            first[i] += x
            first[D[i]] -= x
            second[D[i]] += x
            second[D[D[i]]] -= x
        projected.extend((first, second))
    cycles = fmpz_mat(projected)
    if not (cycles*B).is_zero():
        raise ArithmeticError("Projected winding paths are not absolute cycles")
    rank = (cycles*dual).rank()
    if rank > target or rank % 2:
        raise ArithmeticError("Inconsistent cubic winding rank")
    return dict(level=level, index=size, cusps=B.ncols(), genus=genus, e3=e3,
                relative=dual.ncols(), base_genus=base_genus, target=target,
                auxiliary=ell, sturm_bound=bound, winding_rank=rank,
                indices=list(range(1, bound + 1)))


if __name__ == "__main__":
    for p in AUXILIARY:
        for level in (p, 2*p):
            row = cubic_rank(level)
            row.pop("indices")
            print(row, flush=True)
