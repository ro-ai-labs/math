"""Paper 08. Check the equation of the torsor and its local certificates."""

from sympy import Matrix, Poly, ZZ, discriminant, expand, rem, resultant, symbols


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def main():
    t, u, v, w = symbols("t u v w")
    p = t**3 - t**2 - 5*t + 4

    def trace(a):
        reduced = Poly(rem(a, p, t), t)
        return sum(reduced.nth(i)*s for i, s in enumerate((3, 1, 11)))

    x = -33*t**2 + 11*t + 163
    y = (-24*x - 147)/2
    require(rem(4*y**2 - 4*(x**3 + 7*x**2 - 490*x + 6762) - 49, p, t) == 0,
            "lift off the curve")
    change = Matrix([[-1, -1, -2], [6, 1, 1], [-2, 0, -1]])
    require(abs(change.det()) == 7, "coordinate change")
    U, V, W = change*Matrix([u, v, w])
    z = U*(3*t-1) + V*(t**2+t-4)
    require(expand(trace(z)) == 0 and trace(x) == 137, "traces")
    form = resultant(p, z, t) + 4*trace(z**2)*W - trace(z*x)*W**2 + 731*W**3
    G = (v**3 + (3*w-14*u)*v**2 + (12*u**2+8*u*w+12*w**2)*v
         - 5*u**3 - u**2*w + 24*u*w**2 - 5*w**3)
    require(expand(form-49*G) == 0, "ternary cubic")
    require(rem(G.subs({u: 1, v: 3*t**2+2*t-5, w: -2}), p, t) == 0, "cubic point")
    # Fisher's sha3eqns.40000-49999, entry 49379 b 2, second line.
    coeffs = (1, 5, 9, -6, -9, -1, -19, -12, 28, -14)
    monomials = (u**3, v**3, w**3, u*u*v, u*u*w, v*v*u, v*v*w, w*w*u, w*w*v, u*v*w)
    fisher = sum(c*m for c, m in zip(coeffs, monomials))
    B = Matrix([[63, -44, 222], [85, 131, 73], [-59, 21, 92]])
    pullback = G.subs(dict(zip((u, v, w), B*Matrix([u, v, w]))), simultaneous=True)
    require(B.det() == 3308393 and expand(pullback - B.det()*fisher) == 0,
            "Fisher's second line")
    d, X = -67, t-22
    twist = X**3-d*X**2-10*d**2*X-(79*d**3+1)//4
    require(expand(twist) == t**3+t**2-46386*t+6949429, "Jacobian model")
    d = discriminant(G.subs(w, 1), v)
    require(discriminant(d, u) == -2**12*3**15*11**5*67**15*1013**3, "affine locus")
    require(discriminant(G.subs({w: 0, u: 1}), v) == -13*1471, "line at infinity")
    for prime, root in ((2, 1), (3, 1), (11, 7), (13, 4), (1013, 467), (1471, 860)):
        point = {u: 1, v: root, w: 0}
        require(G.subs(point) % prime == 0 and
                any(G.diff(i).subs(point) % prime != 0 for i in (v, w)),
                f"singular or missing point at {prime}")
    h = Poly(G.subs({u: 33+67*t, v: 19, w: 1}) / 67**2, t, domain=ZZ)
    require(h.trunc(67).as_expr() == -26*t-19 and h.eval(7) % 67 == 0, "67-adic point")
    print("Cubic equation and all local solubility certificates verified.")


if __name__ == "__main__":
    main()
