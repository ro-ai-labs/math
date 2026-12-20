"""Pure 109 branch certificate. Requires python-flint 0.9.0.

Run python3 -BO verify_pure109.py in the companion directory.
The exact H_k conclusion also uses the integral ray-unit theorem for the
mixed ratios and the Artin action, which are external to this script.
"""
from math import prod

from flint import acb, acb_poly, arb, ctx

from verify_cyclic_trace import e, powers, require, orbit, gamma_table


def table(lam):
    T = (lam-1)/19
    S = T/lam
    t, s = (T-31)/109, (S+9)/109
    roots = [e(arb(j)/109) for j in range(109)]
    N = 10**6
    p, q = abs(e(t)), abs(e(s))
    require(p < 1 and q < 1, "periods")
    error = sum(r**(N+1)/((N+1)*(1-r)*(1-p)*(1-q)) for r in (p, q))
    require(error < arb("1e-13"), "tail")
    pad = acb(arb(0, error.upper()), arb(0, error.upper()))
    # Collect by residues before evaluation of the finite Fourier sums.
    a = [acb(0)]*109
    for n, (x, y) in enumerate(zip(powers(t, N), powers(s, N)), 1):
        den = n*(1-x)*(1-y)
        a[n % 109] += x/den
        a[-n % 109] -= y/den
    log0 = sum(a) + pad
    V = [(sum(a[l]*roots[l*j % 109] for l in range(109)) + pad - log0).exp()
         for j in range(109)]
    phi = [prod(V[89*h % 109] for h in orbit(k)) for k in range(109)]
    U = {}
    for k, power in ((1, 105), (65, 2), (-1, 4), (-65, 107)):
        w = prod(phi[k*26**j % 109] for j in range(9))/phi[k]**9
        # The exact argument shows w is a 109th root of unity.
        hits = [i for i in range(109) if w.overlaps(roots[9*i % 109])]
        require(hits == [power], ("normalization", k))
        U[k] = (-lam.sqrt())**3 * phi[k] * roots[power]
        require(arb(3)/5 < abs(U[k]) < arb(5)/3, ("size", k))
        require(abs(U[k]) < arb(3)/4 or abs(U[k]) > arb(4)/3, ("size gap", k))
    for k in (1, 65):
        require(abs(U[k]*U[-k]-1) < arb(1)/100, ("inversion", k))
    return U


def field(beta, U):
    t = beta-beta**2
    r = 2*beta**2-1
    roots = acb_poly([1, -t, 2+t, -t, 1]).roots(tol=arb("1e-48"))
    w, = [z for z in roots if z.real > 0 and z.imag < 0]
    x, = [z for z in roots if z.real < 0 and z.imag < 0]
    d = r*((w+1/w)-(x+1/x))
    ratio = (w-1/w)*(x-1/x)/d
    require(ratio.contains(1) and not ratio.contains(-1), "Artin orientation")
    u = (w/x).sqrt()
    v = x*u
    require(abs(U[1]/u-1) < arb(1)/100 and abs(U[65]/v-1) < arb(1)/100,
            "square root branches")
    # Compare each conjugate computed from the analytic shifts.
    with ctx.workprec(280):
        lam, = [v for v in acb_poly([-1, 12, 7, 1]).roots(
            tol=arb("1e-78"), maxprec=512) if v.imag > 0]
        T = (lam-1)/19
        gamma = gamma_table(T, T/lam, [e(arb(j)/19) for j in range(19)])
        for k in (1, 65, -1, -65):
            H = prod(gamma[h][j]/gamma[h][0] for h in orbit(k % 109)
                     for j in range(1, 19))
            require(abs(H-x**10/w**9) < arb("1e-30"), ("mixed comparison", k))
            w, x = x, 1/w
    # Arithmetic Frobenius at q acts by the 19th power.
    # Work in the quotient by z^4-8z^3+10z^2-8z+1 modulo 19.
    from flint import nmod_poly
    z = nmod_poly([0, 1], 19)
    f = z**4-8*z**3+10*z**2-8*z+1
    y = (z**19) % f
    require(y == 8*z**3+7*z**2+13*z+10, "Frobenius polynomial")
    require(((z*z-1)*(y*y-1)-14*((z*z+1)*y-(y*y+1)*z)) % f == 0,
            "Frobenius orientation identity")


def main():
    ctx.prec = 220
    beta, = [z for z in acb_poly([-1, -1, 0, 1]).roots(tol=arb("1e-57"))
             if z.imag < 0]
    lam = beta**2+beta-3
    require(pow(26, 27, 109) == 1 and pow(26, 9, 109) != 1,
            "order of beta modulo 109")
    require(pow(65, 54, 109) == 108, "ray generator")
    U = table(lam)
    field(beta, U)
    print("PASS pure 109 phases, inversion, branches and Frobenius")


if __name__ == "__main__":
    main()
