"""Exact residue checks for the normalized higher-rank spectra."""
from math import comb
from pathlib import Path
import json


def require(test, label):
    if not test:
        raise ArithmeticError(label)


def reductions():
    P, _, _ = json.loads(Path(__file__).with_name("period_three_field.json").read_text())
    for p, b, root in [(19, 6, 2), (109, 26, 50)]:
        actual = [(u+v*b+w*b*b) % p for u, v, w in P]
        expected = [comb(36, j)*(-root)**(36-j) % p for j in range(37)]
        require(actual == expected, ("trace polynomial", p))
    b = 6
    f = [1, -b, b*b-2, 2*b*b+b-3, b*b-2, -b, 1]
    require(all((c-comb(6, j)*(-1)**j) % 19 == 0 for j, c in enumerate(f)), "sextic")
    for p, b, k in [(7, 5, 2), (109, 26, 3), (19, 6, 1)]:
        lam = (b*b+b-3) % p
        tr = (2*b*b-2*b-1) % p
        require((b**3-b-1) % p == 0 and pow(lam, k, p) == 1, ("base", p))
        if p == 19:
            require(tr == 2, "X = 1")
            continue
        require(pow(tr*tr-4*lam, (p-1)//2, p) == p-1, ("nonsquare", p))
        traces = [2, tr]
        for j in range(k):
            traces.append((tr*traces[-1]-lam*traces[-2]) % p)
        y = traces[2]*pow(lam, -1, p) % p
        if p == 7:
            require((lam, tr, y) == (6, 4, 3), "quadratic at seven")
            require((b+3*y) % 7 == (b*b-1-3) % 7 == 0, "sum at seven")
        else:
            require((lam, tr, traces[3], y) == (45, 100, 50, 87), "quadratic at 109")
            require((tr*tr-4*lam) % p == 10, "discriminant at 109")
    print("PASS normalized spectra, residue identities at norms 7, 19, 109")


if __name__ == "__main__":
    reductions()
