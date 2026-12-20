"""Exact checks for the slit derivative and its compatible half at discriminant -31.

Use python3 -B verify_slit_derivative.py with python-flint 0.9.0.
The two box sums use different bases and different finite inverses.
The independent root check uses Bernoulli corrections at 13 and 17.
"""

from itertools import product

from verify_bernoulli_defect import (
    DELTA, ONE, T, add, cross, dot, mul, norm, pull, require, scale,
)
from verify_wall_units import square_root_signs


A = (1, 1, 0)
B = (2, -1, 1)
PI = (2, 1, 0)
OPEN = (A, T, mul(T, A))
CHI = tuple(0 if i == 0 else 1 if pow(i, 5, 11) == 1 else -1 for i in range(11))


def residue(x):
    return dot(x, (1, -2, 4)) % 11


def differences(steps):
    """Solve f(x) - f(x+h) = old(x) with zero mean."""
    f = CHI
    for h in steps:
        require(h % 11 != 0, "vanishing step")
        w = [0]*11
        for i in range(10):
            w[(i+1)*h % 11] = w[i*h % 11]-f[i*h % 11]
        mean, rem = divmod(sum(w), 11)
        require(rem == 0, ("nonintegral inverse", steps))
        old, f = f, [v-mean for v in w]
        require(all(f[x]-f[(x+h) % 11] == old[x] for x in range(11)), steps)
    return f


def box_weights(steps):
    """Direct geometric factors evaluated on the nonconstant frequencies."""
    weights = []
    for x in range(11):
        value = -sum(i*j*k*CHI[(x+dot(steps, (i, j, k))) % 11]
                     for i, j, k in product(range(11), repeat=3))
        q, rem = divmod(value, 11**3)
        require(not rem, ("box integrality", steps))
        weights.append(q)
    return weights


def geometry():
    rotated = (ONE, mul(T, B), T)
    for basis, total in ((OPEN, -1), (rotated, 0)):
        rays = tuple(map(residue, basis))
        require(abs(dot(basis[0], cross(*basis[1:]))) == 1, basis)
        require(differences(rays)[sum(rays) % 11] == total, basis)
        require(box_weights(rays) == differences(rays), rays)
    a, b = (-1, -2, 1), (0, -1, -2)
    c, d = pull(a, B), pull(b, B)
    require(add(c, d) == scale(3, b), "subdivision")
    cols = (cross(b, c), cross(c, a), cross(a, b))
    require(dot(a, cols[0]) == 11, "orientation")
    steps = (1, -6, 1)
    closed = (scale(-1, OPEN[2]), scale(-1, A), T)
    for v, h, p in zip(cols, steps, closed):
        require(all((x-h*y) % 11 == 0 for x, y in zip(v, DELTA)), v)
        require(mul(mul(PI, T), v) == scale(11, p), p)
    f = box_weights(steps)
    require(all(f[t] == f[(sum(steps)-t) % 11] for t in range(11)), "reflection")
    return f


def turns(R, weights):
    labels = {s*pow(2, j, R) % R: j for j in range(R//3) for s in (-1, 1)}
    require(len(labels) == 2*R//3, "norm labels")
    by_y = [0]*R
    opened, closed = [0]*(R//3), [0]*(R//3)
    f = differences((-R, -2*R, 2*R))
    inverse = pow(R, -1, 11)
    for x, y, z in product(range(1, R+1), repeat=3):
        n = norm((x, x+y+z, z))
        if n % 3:
            value = f[(-x-2*y+2*z) % 11]
            opened[labels[n % R]] += value
            by_y[y-1] += value
    for x, y, z in product(range(R), repeat=3):
        n = norm((-y, z-x-y, -x))
        if n % 3:
            require(z % 3, "point on excluded plane")
            closed[labels[n % R]] += weights[(inverse*(x-6*y+z)) % 11]
    require(opened == closed, ("closed and open", R))
    if R == 3:
        require(by_y == [0, -1, 0], by_y)
    return opened


def main():
    weights = geometry()
    previous = [-1]
    for R in (3, 9, 27, 81):
        current = turns(R, weights)
        m = len(previous)
        require([sum(current[j::m]) for j in range(m)] == previous, ("projection", R))
        if R > 3:
            require(square_root_signs(R) == [(-1)**v for v in current], ("signs", R))
        if R == 9:
            require(current == [0, -4, 3], current)
        if R == 27:
            require(current == [26, -4, 2, -7, 8, 18, -19, -8, -17], current)
        previous = current
        print(f"PASS R={R} with {len(current)} exact corrections and sum {sum(current)}.")


if __name__ == "__main__":
    main()
