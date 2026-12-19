"""Classical torsion at Gamma_0(L), p | L. Requires python-flint.

The Smith calculation uses actual group matrices in monomial coordinates.
The proposed generators are then tested separately in the falling factorial
basis. Run with python3 -BO verify_classical_torsion.py.
"""

from math import comb
from flint import fmpz_mat


def require(condition, *details):
    if not condition:
        raise ArithmeticError(details)


def vp(n, p):
    if n <= 0:
        raise ValueError(n)
    v = 0
    while n % p == 0:
        v += 1
        n //= p
    return v


def predicted(p, a, d):
    terms = {}
    for i in range(d+1):
        if (d-2*i) % (p-1):
            continue
        r = (min(a, 1+vp(d, p)) if i == d else
             min(vp(i+1, p), 1+vp(d+2, p)))
        if r:
            terms[i] = r
    return terms


def relations(p, a, d, mod):
    # A generator of the units modulo p^2 generates at all odd p powers.
    u = next(t for t in range(2, p*p)
             if t % p and all(pow(t, j, p*p) != 1 for j in range(1, p*(p-1))))
    rows = []
    for j in range(d+1):
        rows.append([comb(j, i) if i < j else 0 for i in range(d+1)])
        rows.append([comb(d-j, i-j)*pow(p, a*(i-j), mod) % mod
                     if i > j else 0 for i in range(d+1)])
        rows.append([(pow(u, d-2*j, mod)-1) if i == j else 0 for i in range(d+1)])
    return rows


def stirling(d):
    rows = [[1]+[0]*d]
    for j in range(1, d+1):
        prev = rows[-1]
        rows.append([0]+[prev[i-1]+i*prev[i] for i in range(1, d+1)])
    return rows


def check(p, a, d):
    # Cap the quotient strictly beyond any expected elementary divisor.
    cap = 3
    while p**(cap-1) <= d+2:
        cap += 1
    mod = p**cap
    rel = relations(p, a, d, mod)
    truncation = [[mod*int(i == j) for i in range(d+1)] for j in range(d+1)]
    H = fmpz_mat(rel+truncation).hnf()
    S = fmpz_mat(H.tolist()[:d+1]).snf()
    got = [int(S[i, i]) for i in range(d+1) if S[i, i] != 1]
    expected = predicted(p, a, d)
    require(got == sorted(p**r for r in expected.values()), p, a, d, got, expected)
    table = stirling(d)
    checked = 0
    for i, r in expected.items():
        modulus = p**r
        v = [row[i] % modulus for row in table]
        require(v[i] == 1, "pivot", i)
        for row in rel:
            require(sum(x*y for x, y in zip(v, row)) % modulus == 0,
                    "invariance", p, a, d, i)
        for ell in sorted({2, 3, 5, 7, p}):
            for j in range(d+1):
                # Apply each translation-dilation representative directly.
                w = sum(comb(j, k)*pow(ell, k, modulus)*v[k] *
                        sum(pow(b, j-k, modulus) for b in range(ell))
                        for k in range(j+1)) % modulus
                if ell == p:
                    require(w == 0, "Up", p, a, d, i, j)
                else:
                    require((w-ell**(i+1)*v[j]) % modulus == 0,
                            "Uell", p, a, d, i, j)
                    w += ell**(d-j)*v[j]
                    require((w-(ell+1)*ell**i*v[j]) % modulus == 0,
                            "Tell", p, a, d, i, j)
                checked += 1
    return len(got), checked


def main():
    cases = {(p, a, d) for p in (3, 5, 7, 11)
             for a in (1, 2, 3) for d in range(2, 39, 2)}
    cases.update([(3, 3, 52), (5, 2, 48), (7, 2, 96), (3, 4, 54)])
    counts = [check(*case) for case in sorted(cases)]
    for case in ((3, 3, 52), (3, 4, 54), (5, 2, 48), (7, 2, 96)):
        print(case, predicted(*case))
    print("PASS.", len(cases), "Smith forms,", sum(n for n, _ in counts),
          "cyclic summands and", sum(k for _, k in counts), "Hecke coordinates.")


if __name__ == "__main__":
    main()
