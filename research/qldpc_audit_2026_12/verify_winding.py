"""Exact finite checks for the flat-quotient paper. Python 3.10+."""

from fractions import Fraction as Q
from itertools import permutations, product
from math import comb, factorial


def require(ok, *data):
    if not ok:
        raise ArithmeticError(data)


def lattices(b):
    """Column Hermite bases (u,0),(v,w) for all index b sublattices."""
    for u in range(1, b+1):
        if b % u == 0:
            for v in range(u):
                yield u, v, b//u


def periods(D, basis):
    """List nonzero period vectors up to sign, l1 norm <= D."""
    u, v, w = basis
    for j in range(0, D+1, w):
        y = j//w
        low = 1 if j == 0 else j-D
        for i in range(low+(v*y-low) % u, D-j+1, u):
            x = (i-v*y)//u
            yield i, j, x, y


def check_lattices(D):
    b = D*D//2
    total = admissible = minimizers = 0
    for basis in lattices(b):
        total += 1
        vectors = list(periods(D, basis))
        require(vectors, "no short period", D, basis)
        if any(abs(i)+j < D-1 for i, j, _, _ in vectors):
            continue
        for c1, c2 in [(1, 0), (0, 1), (1, 1)]:
            # A reflection on a fiber of length D fixes zero or two vertices.
            for fixed in (0, 2):
                count = b  # horizontal fibers
                seams = set()
                for i, j, x, y in vectors:
                    if (c1*x + c2*y) % 2:
                        lifts = fixed
                        seams.add((i, j))
                    else:
                        lifts = D
                    if abs(i)+j < D:
                        if lifts:
                            break  # fails the required distance
                        count += 4*b*comb(D-1, j)
                    else:
                        count += (b//D)*comb(D, j)*lifts
                else:
                    admissible += 1
                    require(count >= 3*b, "counterexample", D, basis, seams, count)
                    if count == 3*b:
                        minimizers += 1
                        require(not fixed and seams == {(D//2, D//2), (-D//2, D//2)},
                                "unexpected minimizer", D, basis, seams)
    require(minimizers == 1, D, minimizers)
    return total, admissible, minimizers


def check_spectrum(reflected):
    terms = set(permutations((0, 1, 2)))
    if reflected:
        terms.update(permutations((0, 0, 1)))
    vectors = list(product((0, 1), repeat=3))

    def phase(a, b, c):
        return (-1)**sum(a[i]*b[j]*c[k] for i, j, k in terms)

    def dot(u, v):
        return sum(x*y for x, y in zip(u, v))

    rows = [[phase(a, b, c) for b in vectors for c in vectors] for a in vectors]
    gram = [[dot(row, col) for col in rows] for row in rows]
    spectra, ranks = [], []
    for k in vectors:
        char = [(-1)**dot(k, v) for v in vectors]
        image = [dot(row, char) for row in gram]
        require(image == [image[0]*x for x in char], "Walsh vector", k)
        spectra.append(Q(image[0], 512))
        contractions = {tuple(phase(k, b, c) for c in vectors) for b in vectors}
        rank = len(contractions).bit_length()-1
        require(2**rank == len(contractions), k)
        ranks.append(rank)
    expected = [10, 4, 4, 3, 3, 3, 3, 2] if reflected else [11]+[3]*7
    require(sorted(spectra, reverse=True) == [Q(x, 32) for x in expected], spectra)
    require(max(ranks) == (3 if reflected else 2), ranks)
    return expected


def exp_bound(x):
    """Upper bound by a finite Taylor sum and geometric tail."""
    require(0 <= x < 1)
    return sum(x**j/factorial(j) for j in range(10)) + x**10/factorial(10)/(1-x/11)


def check_constants():
    # Squared ratio bound at the largest flagged phase fault probability.
    q = Q(1, 200)
    require(16 < 24*(1-20*q)**2*(1-q)**36)
    # 0 < p <= 1/500, Dp <= 1/10. Use rational bounds for each term.
    p = Q(1, 500)
    require(20*p/10 + 16*(2*p)**4 < Q(5, 1000))
    require(3*exp_bound(6*(Q(1, 10)+p)/(1-6*p)) < Q(560, 100))
    require(40*exp_bound(8*p/10)*(exp_bound(Q(4, 10))-1) < 21)
    require(Q(3, 10)*(25*p)**4/(1-5*p) < Q(2, 10**6))
    require(comb(96, 8)*p**4/8 < Q(266, 1000))
    require(18*(500*(33*p)**3)**6 < Q(1, 1000))
    for D in (4, 6, 8, 50):
        B = comb(D, D//2)
        E = comb(D, 2*(D//4))
        ratio = (Q(588, 100)+21*p*B)/(Q(995, 1000)*(1+E))
        require(ratio < 1, D, ratio)
        print(f"D={D}: upper ratio at p=1/500 is below {(int(10000*ratio)+1)/10000:.4f}")


if __name__ == "__main__":
    results = [check_lattices(D) for D in range(4, 65, 2)]
    print("Bases, cases passing the short-period test, minimizers:",
          *(sum(col) for col in zip(*results)))
    print("Ordinary and reflected Schmidt squares, units of 1/32:",
          check_spectrum(False), check_spectrum(True))
    check_constants()
