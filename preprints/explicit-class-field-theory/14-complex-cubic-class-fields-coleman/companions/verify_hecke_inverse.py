"""Finite Fourier inversion checks for Section 9 of hecke_slit.tex.

Run python3 -B verify_hecke_inverse.py with python-flint 0.9.0.
These tests start after analytic extraction of the primitive masses.
They exercise all characters through conductor 27 over a split prime field.
"""

from math import gcd

from flint import fmpz, nmod_mat


P = 1783


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


def fourier_tables(m):
    require(fmpz(P).is_prime() and (P-1) % m == 0, "split prime")
    root = next(r for r in range(2, P) if pow(r, m, P) == 1
                and all(pow(r, m//l, P) != 1 for l in (3, 11)))
    w = [pow(root, i, P) for i in range(m)]
    minus = nmod_mat([[w[-a*b % m] for b in range(m)] for a in range(m)], P)
    plus = nmod_mat([[w[a*b % m] for b in range(m)] for a in range(m)], P)
    return w, minus, plus


def check_layer(q):
    m, order = 11*q, q//3
    w, minus, plus = fourier_tables(m)
    labels = {s*pow(2, j, q) % q: j for j in range(order) for s in (-1, 1)}
    require(len(labels) == 2*order, "labels")
    chi = [0 if not n else 1 if pow(n, 5, 11) == 1 else -1 for n in range(11)]
    base = [[chi[(a-2*b) % 11] for b in range(m)] for a in range(m)]
    norms = [[(a**3+a*b*b+b**3) % q for b in range(m)] for a in range(m)]
    primitive = [(j, k) for j in range(m) for k in range(m) if gcd(gcd(j, k), m) == 1]
    require(pow(3, 5, 11) == 1 and pow(3, 10, P) != 1, "tail period")
    depth = 2 if q == 9 else 3
    geometric = pow(1-pow(3, -10, P), -1, P)
    coeff = [(pow(3, h, m), pow(3, -2*h, P)*(1 if h < depth else geometric) % P)
             for h in range(depth+5)]
    for index in range(order):
        if index % 3 == 0:
            continue
        def twist(n):
            return w[(m//order)*index*labels[n] % m] if n in labels else 0
        # Mix in a lower-conductor function and the unrestricted base.
        values = nmod_mat([[base[a][b]*(1+twist(n)+pow(twist(n), 3, P)) % P
                            for b, n in enumerate(row)] for a, row in enumerate(norms)], P)
        spectrum = (minus*values*minus)*pow(m*m, -1, P)
        # Exact periodic tail of the mass after removing factors prime to m.
        masses = {(j, k): sum(c*int(spectrum[j*h % m, k*h % m]) for h, c in coeff) % P
                  for j, k in primitive}
        jump = nmod_mat(m, m, P)
        for j, k in primitive:
            jump[j, k] = (masses[j, (k+m//3) % m]-masses[j, k]) % P
        recovered = plus*jump*plus
        for a in range(m):
            for b in range(m):
                pred = (w[-b*(m//3) % m]-1)*base[a][b]*twist(norms[a][b]) % P
                require(int(recovered[a, b]) == pred, (q, index, a, b))
        extracted = {norms[a][1]: int(recovered[a, 1])*pow(w[-m//3]-1, -1, P) % P
                     for a in range(m) if base[a][1] == 1}
        require(len(extracted) == q, "surjectivity on second coordinate one")
        for h in range(order):
            total = sum(extracted[pow(2, j, q)]*w[-(m//order)*j*h % m]
                        for j in range(order))
            require(total % P == order*int(h == index), ("character", q, h, index))
    print(f"PASS Q={q} with {2*order//3} primitive twists and {len(primitive)} primitive vectors.")


if __name__ == "__main__":
    for q in (9, 27):
        check_layer(q)
