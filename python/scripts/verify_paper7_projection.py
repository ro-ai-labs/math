"""Check the exact-level projection of Paper 07 against Manin oldspaces.

For each sign space, invert the local operators on q-expansions over Q.
Compare their good coefficients with the rank modulo both degeneracy
maps from every relevant lower level. All equalities use the Sturm bound.
"""

from itertools import product
from math import gcd, prod

from flint import fmpq_mat, fmpz_mat
from sympy import factorint

from ecdlp_barriers.fricke_products import _cusp_rows, _theta_basis
from ecdlp_barriers.fricke_simultaneous import _pivots, _signed


def projections(p, M):
    factors = tuple(sorted(factorint(M)))
    chi = tuple(1 if pow(q, (p-1)//2, p) == 1 else -1 for q in factors)
    index = (p+1) * prod(q+1 for q in factors)
    bound = index // 6
    # Inert auxiliary primes are already new. The only possible
    # missing primes are the split factors and p (if S_2(M) != 0).
    local = [q for q, x in zip(factors, chi) if x == 1]
    if M == 11:
        local.append(p)
    elif M not in (6, 10):
        raise ValueError("Check the genus before omitting the p-projection")
    length = max(local) * bound
    old = []
    for q in local:
        level = p*M//q
        for row in _cusp_rows(level, length, index//(q+1)):
            old.append(row)
            old.append([row[k//q-1] if k % q == 0 else 0 for k in range(1, length+1)])
    old = [old[i] for i in _pivots([r[:bound] for r in old])]
    theta, E = _theta_basis(p, length)
    ranks = []
    for signs in product((-1, 1), repeat=len(factors)):
        eta = dict(zip(factors, signs))
        eta[p] = -prod(chi)
        # _signed uses the inert convention, with a minus at each prime.
        weights = tuple(-s*x for s, x in zip(signs, chi))
        forms = [_signed(t, E, M, factors, weights, length)[1:] for t in theta]
        all_rows = old + forms
        pivots = _pivots([r[:bound] for r in all_rows])
        source = [all_rows[i] for i in pivots]
        rank = len(pivots)-len(old)
        B = fmpz_mat([r[:bound] for r in source])
        cols = _pivots(B.transpose().tolist())
        square = fmpz_mat([[r[i] for i in cols] for r in source])
        inverse = square.inv()
        original = fmpq_mat([[r[i] for i in cols] for r in forms]) * inverse
        projected = original
        identity = fmpq_mat(len(source), len(source))
        for i in range(len(source)):
            identity[i, i] = 1
        for q in local:
            images = fmpz_mat([r[q-1:q*bound:q] for r in source])
            U = fmpq_mat([[r[i] for i in cols] for r in images.tolist()]) * inverse
            if U*B != images:
                raise ArithmeticError(f"U_{q} is not stable at {p,M,signs}")
            projected = (q-1)*projected*(q*identity + eta[q]*U).inv()
        # The local operators leave the new component unchanged, even
        # before discarding the coefficients at bad indices.
        if any(any(row[len(old):]) for row in (projected-original).tolist()):
            raise ArithmeticError(f"New projection changed modulo oldforms at {p,M,signs}")
        good = [i for i in range(bound) if gcd(i+1, p*M) == 1]
        data = (projected*B).tolist()
        recovered = fmpq_mat([[r[i] for i in good] for r in data]).rank()
        if recovered != rank:
            raise ArithmeticError(f"Projection rank differs from old quotient at {p,M,signs}")
        ranks.append(rank)
    return ranks


if __name__ == "__main__":
    expected = {(23, 6): [1, 0, 0, 0], (23, 10): [0, 1, 1, 0],
                (23, 11): [1, 1], (47, 6): [2, 1, 0, 0], (47, 10): [1, 2, 2, 1]}
    for (p, M), ranks in expected.items():
        if projections(p, M) != ranks:
            raise ArithmeticError(f"Unexpected projection ranks for {p,M}")
        print(p, M, ranks, flush=True)
