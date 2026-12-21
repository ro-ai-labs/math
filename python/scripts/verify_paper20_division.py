"""Cross-check Paper 20, Corollary 2.5 by evaluating Paper 03's elliptic ratios.

Use the unit square lattice and u=(1-i)/4. Rescaling the lattice multiplies
both logarithmic derivatives by the same factor, which cancels in the ratio.
All coordinates, including kernel membership, are exact until evaluation in Acb.
"""
from pathlib import Path
import sys

from flint import acb, acb_series, arb, ctx

PAPERS = Path(__file__).resolve().parents[2] / "preprints/explicit-class-field-theory"
sys.path.insert(0, str(PAPERS / "20-sharp-gaussian-extremality-maximizer-classification"))

from verify_paper20 import IndepGaussianEngine, require  # noqa: E402


def moduli():
    """Cover every sporadic modulus and both signs of the norm-505 exception."""
    for r in range(-17, 18, 2):
        for s in range(-16, 17, 2):
            if 1 < r*r+s*s <= 289 and (r-s-1) % 4 == 0:
                yield r, s
    yield (-19, -12)
    yield (-19, 12)


def check_modulus(engine, c):
    r, s = c
    n = r*r + s*s
    # E[c] lies in E[n]. The two congruences test c*(x+iy)/n in Z[i].
    kernel = [(x, y) for x in range(n) for y in range(n)
              if (r*x-s*y) % n == (r*y+s*x) % n == 0]
    require(len(kernel) == n and kernel[0] == (0, 0), f"Kernel size at {c}")
    points = kernel[1:]
    i = acb(0, 1)
    u = (1-i)/4
    e = u.elliptic_p(i)

    def f(z):
        jet = acb_series([z, 1], 2).elliptic_p(i)
        value = jet[1] / (2*(jet[0]-e))
        require(value.is_finite() and not value.contains(0), f"Singular evaluation at {c}")
        return value

    values = {}
    for x, y in points:
        z = acb(x, y)/n
        values[x, y] = (f(z), f(z+u), f(z-u))

    units = 0
    for m, j in kernel:
        # Multiplication by c identifies this kernel with Gaussian residues mod c.
        k = ((r*m-s*j)//n, (r*j+s*m)//n)
        expected = engine.eval_k_plus_full_matrix(k, c)
        # a = k+(1-k)c acts by k on E[c] and fixes both translates by ±u.
        images = [((k[0]*x-k[1]*y) % n, (k[0]*y+k[1]*x) % n) for x, y in points]
        invertible = (0, 0) not in images
        require(invertible == (expected is not None), f"Unit test at {c}, {k}")
        if not invertible:
            continue
        units += 1
        total = acb(0)
        for p, ap in zip(points, images):
            v, vp, vm = values[p]
            w, wp, wm = values[ap]
            total += w/v - (wp/vp + wm/vm)/2
        result = total / (4*i*acb(r, s))
        require(result.contains(expected) and abs(result-expected) < arb(2)**-160,
                f"At {c}, {k} the ratio gives {result}, expected {expected}")
    return units, units * (n-1)


def main():
    engine = IndepGaussianEngine()
    count = units = summands = 0
    old_precision = ctx.prec
    ctx.prec = 224
    try:
        for c in moduli():
            u, t = check_modulus(engine, c)
            count += 1
            units += u
            summands += t
    finally:
        ctx.prec = old_precision
    print(f"Acb verified {units:,} signed values on {count} moduli "
          f"using {summands:,} nonzero kernel summands.")


if __name__ == "__main__":
    main()
