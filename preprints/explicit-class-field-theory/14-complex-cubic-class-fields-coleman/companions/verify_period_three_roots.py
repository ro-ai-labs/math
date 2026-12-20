"""Identify the analytic period-three solution with units of the ray field.

Uses python-flint 0.9.0. All decisive comparisons use rigorous balls.
"""
from pathlib import Path
import json
from math import prod

from flint import acb, acb_mat, acb_poly, arb, arb_mat, ctx

from verify_cyclic_trace import e, gamma_table, orbit, require
from verify_period_three_phases import phases

I = tuple(sorted({min(orbit(k)) for k in range(1, 109)}))
J = range(19)
INDEX = {h: k for k in I for h in orbit(k)}
TABLE = {s*6**i % 19: (s, s*pow(26, -i, 109) % 109)
         for i in range(9) for s in (-1, 1)}
LISTS = [(1, m, -1-m) for m in range(1, 5)]


def move(k, r):
    return INDEX[k*r % 109]


def polys(beta):
    coeffs = json.loads(Path(__file__).with_name("period_three_field.json").read_text())
    return [acb_poly([a+b*beta+c*beta**2 for a, b, c in row]) for row in coeffs]


def roots(f):
    r = f.roots(tol=arb("1e-95"), maxprec=1536)
    require(len(r) == f.degree() and all(z.is_finite() for z in r), "isolation")
    return r


def embedding():
    bs = roots(acb_poly([-1, -1, 0, 1]))
    beta, = [b for b in bs if b.imag < 0]
    real, = [b.real for b in bs if b.imag.contains(0)]
    P, _, _ = polys(real)
    rr = roots(P)
    for i, z in enumerate(rr):
        require(-2 < z.real < 2 and z.imag.contains(0), "real embedding")
        require(all(abs(z.real-y.real) > 0 for y in rr[:i]), "separate real roots")
    return beta, real


def analytic(lam):
    T = (lam-1)/19
    S = T/lam
    zeta = [e(arb(j)/19) for j in J]
    gamma = gamma_table(T, S, zeta)
    phase = phases()
    Z = {}
    for k in I:
        Z[k] = zeta[phase[k][2]]*prod(gamma[h][1]/gamma[h][0] for h in orbit(k))
    transported = table(Z)
    for k in I:
        l, m, _ = phase[k]
        for j in J:
            v = prod(gamma[h][j]/gamma[h][0] for h in orbit(k))
            direct = zeta[(l*j+m*j*j-39*j**3) % 19]*v
            require(abs(direct-transported[k][j]) < arb("1e-46"), ("transport", k, j))
    print("PASS 684 comparisons with direct gamma products")
    return Z


def reconstruct(beta, real, Z):
    """Repeat the search for P and the two interpolation numerators.

    This rounding step is for reproducibility only. The proof subsequently
    verifies the proposed coefficients without any height hypothesis.
    """
    from flint import fmpz_poly

    inverse = arb_mat([[1, real, real**2], [1, beta.real, (beta**2).real],
                       [0, beta.imag, (beta**2).imag]]).inv()
    scale = fmpz_poly([0, 1])**167
    cubic = fmpz_poly([-1, -1, 0, 1])

    def recognize(z):
        z *= beta**(-167)
        coords = (inverse*arb_mat([[0], [z.real], [z.imag]])).entries()
        rounded = [(u+arb(1)/2).floor().unique_fmpz() for u in coords]
        require(None not in rounded, "ambiguous rounding")
        t = fmpz_poly(rounded)*scale % cubic
        return [int(t[i]) for i in range(3)]

    xi = {k: z+1/z for k, z in Z.items()}
    delta = (beta**2+beta-4).sqrt()
    P, A, B = acb_poly([1]), acb_poly([0]), acb_poly([0])
    for k in I:
        factor = acb_poly([-xi[k], 1])
        A = A*factor+P*xi[move(k, 6)]
        B = B*factor+P*(Z[k]-1/Z[k])*delta
        P *= factor
    data = [[recognize(f[i]) for i in range(n)]
            for f, n in [(P, 37), (A, 36), (B, 36)]]
    require(data == json.loads(Path(__file__).with_name("period_three_field.json").read_text()),
            "reconstructed polynomials")
    print("PASS reconstruction of the three coefficient arrays from gamma values")


def candidate(beta, Z):
    P, A, B = polys(beta)
    D = P.derivative()
    xs = roots(P)
    radical = (beta**2+beta-4).sqrt()
    ts = {}
    units = {}
    eps = arb("1e-40")
    for k in I:
        z = Z[k]
        t, = [x for x in xs if abs(x-z-1/z) < eps]
        ts[k] = t
        units[k] = (t+B(t)/(D(t)*radical))/2
        require(abs(units[k]-z) < eps, ("candidate branch", k))
    require(abs(ts[24]-acb(arb("1.341565"), arb("-1.915437"))) < arb("1e-5"),
            "starting root for the optional PARI comparison")
    for k, t in ts.items():
        require(all(abs(t-ts[j]) > arb(1)/10000 for j in I if k != j), "separate roots")
        require(abs(A(t)/D(t)-ts[move(k, 6)]) < eps, "automorphism")
        require(1 < 4*abs(units[k]) and abs(units[k]) < 4, "unit size")
    print("PASS real and complex roots, generator permutation and 36 branch choices")
    return units


def table(Z):
    def val(k, t):
        if not t:
            return acb(1)
        s, r = TABLE[t]
        return Z[move(k, r)]**s
    return {k: [val(k, t) for t in J] for k in I}


def equation(U, A, j, jac=False):
    row = {k: acb(0) for k in I}
    total = acb(0)
    for k in I:
        weight = prod(U[k][(j+m) % 19]/U[k][(j-m) % 19] for m in A)
        total += weight
        if jac:
            for m in A:
                for d in (-1, 1):
                    t = (j+d*m) % 19
                    if t:
                        s, r = TABLE[t]
                        row[move(k, r)] += d*s*weight
    return total, row


def verify_jacobian(units):
    # The segment joining the algebraic and analytic tuples is in the box.
    pad = arb(0, arb("1e-39"))
    box = {k: z+acb(pad, pad) for k, z in units.items()}
    U = table(box)
    rows = []
    for A in LISTS:
        _, base = equation(U, A, 0, jac=True)
        for j in range(1, 10):
            _, row = equation(U, A, j, jac=True)
            rows.append([(row[k]-base[k])/box[k] for k in I])
    det = acb_mat(rows).det()
    require(abs(det) > 10**55, "interval Jacobian")
    print("PASS interval Jacobian", det.str(12))


def spectral(A, lam, x, zeta):
    def val(t):
        eps = pow(t, 9, 19)
        return acb(1) if not eps else (1/x if eps == 1 else x/lam)

    def rows(B):
        def row(j):
            if any((m+j) % 19 == 0 for m in B):
                j = -j
            return prod(val(m-j)/val(-m-j) for m in B)
        return [row(j) for j in J]

    a, b = rows(A), rows(tuple(-m for m in A))
    delta = lam**(-6)/prod(val(-m-h) for m in A for h in A)

    def tr3(r):
        t = sum(a[i]*zeta[i*r % 19] for i in J)/(lam-1)
        u = sum(b[i]*zeta[i*r % 19] for i in J)/(lam-1)
        return t**3-3*t*lam*delta*u+3*delta

    spec = {r: tr3(r) for r in range(1, 19)}
    return [(lam**3-1)*sum((zeta[-3*r*j % 19]-1)*v for r, v in spec.items())/19
            - a[j]**3 + a[0]**3 for j in range(10)]


def verify_equations(beta, lam, units):
    xs = roots(acb_poly([lam, 1+2*beta-2*beta**2, 1]))
    x, = [v for v in xs if abs(v**2/lam) > 1]
    require(any(abs(v**2/lam) < 1 for v in xs), "quadratic orientation")
    zeta = [e(arb(j)/19) for j in J]
    require(abs(prod(units.values())-x**2/lam) < arb("1e-50"), "orbit product")
    U = table(units)
    worst = arb(0)
    for sign in (-1, 1):
        for labels in LISTS:
            A = tuple(sign*m for m in labels)
            spec = spectral(A, lam, x, zeta)
            base = equation(U, A, 0)[0]
            for j in range(1, 10):
                error = abs(3*(equation(U, A, j)[0]-base)-spec[j])
                require(error < arb("1e-50"), ("norm test", A, j))
                worst = max(worst, error.upper())
    print("PASS 72 trace residuals, upper bound", worst.str(8))


def verify_bridge(beta, units):
    t = beta-beta**2
    roots4 = roots(acb_poly([1, -t, 2+t, -t, 1]))
    w, = [z for z in roots4 if z.real > 0 and z.imag < 0]
    x, = [z for z in roots4 if z.real < 0 and z.imag < 0]
    u = (w/x).sqrt()
    v = x*u
    pure = {1: u, 65: v, -1: 1/u, -65: 1/v}
    L = {move(k, 26**i): z for k, z in pure.items() for i in range(9)}
    require(len(L) == 36, "four classes")
    U = table(units)
    for k in I:
        h = prod(U[k])
        ratio = L[move(k, 65)]/L[k]**19
        require(abs(h-ratio) < arb("1e-50"), ("quartic norm", k))
    print("PASS 36 quartic residuals")
    for name, elts, reps in (("pure", L, (1, 65)),
                             ("mixed", {k: units[k]*L[k] for k in I}, I)):
        logs = {k: abs(z).log() for k, z in elts.items()}
        M = arb_mat([[logs[move(k, r)] for k in reps] for r in reps])
        det = M.det()
        print(name, "determinant", det.str(12))
        if name == "pure":
            require(arb("-0.33") < det < arb("-0.32"), "pure log lattice")
        else:
            require(153*10**12 < det < 154*10**12, "mixed log lattice")


def main():
    with ctx.workprec(640):
        beta, real = embedding()
        lam = beta**2+beta-3
        Z = analytic(lam)
        reconstruct(beta, real, Z)
        units = candidate(beta, Z)
        verify_equations(beta, lam, units)
        verify_jacobian(units)
        verify_bridge(beta, units)


if __name__ == "__main__":
    main()
