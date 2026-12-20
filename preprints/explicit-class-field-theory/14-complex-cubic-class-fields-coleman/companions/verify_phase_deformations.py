"""Exact checks for phase_deformations.tex. Run python3 -IBO verify_phase_deformations.py.

Python standard library only. Two complete finite interpolation tests check
polynomial identities. The arithmetic checks use the power basis at 3 and
11 and enumerate every residue at the first three positive levels. This
does not compute elliptic gamma values or certify analytic nonvanishing.
"""

from collections import Counter
from itertools import product


def check(ok, message):
    if not ok:
        raise ArithmeticError(message)


def subdivision():
    """Cancel the denominators k*A*B. The degrees in k,d,A,B are <=4,3,3,2
    by summation of powers, so these grids suffice for the polynomial identity.
    """
    for k, d, A, B in product(range(1, 6), range(-1, 3), range(1, 5), range(1, 4)):
        args = [d+(2*j+1-k)*A for j in range(k)]
        left = sum(t*(t*t-(k*A)**2-B*B) for t in args)
        check(left == k*d*(d*d-A*A-B*B), ("subdivision", k, d, A, B))
    print("PASS 240 subdivision evaluations determining the polynomial.")


def triangles():
    """Check all triangle coefficients at once, independently of the coefficient proof.

    Set v3=1 by scaling. Write q_i=|v_i|^2, c_ij=Im(v_i*conj(v_j)).
    For orientation +1, A_i=c_ki/q_k and B_i=c_jk/q_k. Clear the
    denominator 24*q1*q2*q3*c12*c23*c31. This gives a polynomial of
    degree at most six in each real coordinate of v1,v2 and at most
    three in each u_i. Include degenerate points after clearing denominators.
    Orientation -1 negates both sides. All numbers used here are integers.
    """
    trials = 0
    for x, y, X, Y in product(range(-3, 4), repeat=4):
        q = x*x+y*y, X*X+Y*Y, 1
        c = y*X-x*Y, Y, -y
        data = [(c[i-1], c[(i+1) % 3], c[i]*q[i]*q[(i+1) % 3]) for i in range(3)]
        P = c[0]*c[1]*c[2]
        # v1*v2 and v1^2+v2^2+1 as real and imaginary integer parts
        r, s = x*X-y*Y, x*Y+y*X
        h, k = x*x-y*y+X*X-Y*Y+1, 2*(x*y+X*Y)
        for u in product(range(-1, 3), repeat=3):
            total = 0
            for i, (a, b, scale) in enumerate(data):
                D = -u[i]*a+u[(i+1) % 3]*b
                total += scale*D*(D*D-a*a-b*b)
            # Imaginary part of U*(U^2 - sum(v_i^2))*conj(v1*v2)
            f = u[0]*x+u[1]*X+u[2]
            g = u[0]*y+u[1]*Y
            R, I = f*f-g*g-h, 2*f*g-k
            target = -P*((f*I+g*R)*r-(f*R-g*I)*s)
            check(total == target, ("triangle", x, y, X, Y, u))
            trials += 1
    print(f"PASS {trials} triangle evaluations determining the polynomial.")


def mul(v, w, R):
    """Multiply in (Z/R)[T]/(T^3+T-1)."""
    a, b, c = v
    x, y, z = w
    d, e = b*z+c*y, c*z
    return (a*x+d) % R, (a*y+b*x-d+e) % R, (a*z+b*y+c*x-e) % R


def norm(v):
    """Determinant of multiplication, using columns v, T*v, T^2*v."""
    a, b, c = v
    return a*((a-c)**2-b*(c-b))-c*(b*(a-c)-c*(c-b))+b*(b*b-c*(a-c))


ONE = (1, 0, 0)
T = (0, 1, 0)
DELTA = (5, -2, 1)


def local_unit(R):
    """Lift the linear factor, build its projector, and impose identity at 11."""
    roots = [x for x in range(R) if (x**3+x-1) % R == 0]
    check(len(roots) == 1, ("linear factor", R))
    x = roots[0]
    t = pow(3*x*x+1, -1, R)
    e = tuple(t*a % R for a in (x*x+1, x, 1))
    check(mul(e, e, R) == e and mul(T, e, R) == tuple(x*a % R for a in e),
          ("idempotent", R))
    # Lift 1 - 3*e modulo R and 1 modulo 11.
    nu = tuple((b-33*pow(11, -1, R)*a) % (11*R) for a, b in zip(e, ONE))
    check(norm(nu) % R == R-2 and mul(nu, DELTA, 11) == tuple(a % 11 for a in DELTA),
          ("mixed translation", R))
    check(mul(nu, e, R) == tuple(-2*a % R for a in e), ("linear action", R))
    power = ONE
    for j in range(1, R//3+1):
        power = mul(nu, power, 11*R)
        check((power == ONE) == (j == R//3), ("exact order", R, j))
    return nu


def residue_classes():
    """Verify the four bottom terms, rotation of every bin and fiber sizes."""
    a, b = (1, 1, 0), (2, -1, 1)
    check(mul(a, b, 11) == (3, 0, 0) and (norm(a), norm(b)) == (3, 9),
          "bottom primes")
    check(mul(T, DELTA, 11) == mul((9, 0, 0), DELTA, 11), "unit action")
    for v, sign in ((a, -1), (b, -1), (T, 1), ((3, 0, 0), 1)):
        check(pow(v[0]-2*v[1]+4*v[2], 5, 11) == sign % 11, ("character", v))
    residues = set(product(range(3), repeat=3))
    ideals = [{mul(g, y, 3) for y in residues} for g in (a, b)]
    check(ideals[0] & ideals[1] == {(0, 0, 0)}, "bottom intersection")
    units = {y for y in residues if norm(y) % 3}
    check(residues-set.union(*ideals) == units and len(units) == 16,
          "bottom inclusion-exclusion")
    previous, labels = None, {}
    for R in (9, 27, 81):
        m, nu = R//3, local_unit(R)
        if previous is not None:
            check(tuple(a % (11*m) for a in nu) == previous, ("compatible unit", R))
        previous = nu
        old = labels
        labels = {s*pow(2, j, R) % R: j for j in range(m) for s in (-1, 1)}
        check(len(labels) == 2*m, ("bin labels", R))
        counts, fibers = Counter(), Counter()
        for y in product(range(R), repeat=3):
            d = 11*norm(y) % R
            if d % 3 == 0:
                continue
            j = labels[d]
            check(labels[11*norm(mul(nu, y, R)) % R] == (j+1) % m,
                  ("rotation", R, y))
            counts[j] += 1
            base = tuple(a % m for a in y)
            check(j % (m//3) == (old[11*norm(base) % m] if old else 0),
                  ("projection", R, y))
            fibers[base, j] += 1
        check(len(counts) == m and set(counts.values()) == {16*m*m},
              ("counts", R))
        check(set(fibers.values()) == {9}, ("lifts", R))
        print(f"PASS R={R}, {m} bins of {16*m*m}, {len(fibers)} fibers of nine.")


if __name__ == "__main__":
    subdivision()
    triangles()
    residue_classes()
