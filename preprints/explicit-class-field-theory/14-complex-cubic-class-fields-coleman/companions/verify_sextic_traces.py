"""Direct Acb test of the second trace identities for all 60 triples."""
from flint import acb_poly, arb, acb, ctx
from itertools import combinations_with_replacement
from math import prod


def e(w):
    return (2*acb(w)).exp_pi_i()


def require(z, msg):
    if not z:
        raise ValueError(msg)


def gamma_ratios():
    r = arb(1)/19
    lam = next(z for z in acb_poly([-1, 12, 7, 1]).roots(tol=arb("1e-79"), maxprec=512) if z.imag>0)
    T = (lam-1)*r
    S = T/lam
    U = (T+S+4)/7
    zeta = [e(r*i) for i in range(19)]
    rho = arb("0.996")
    N = 31000
    a = [T, U, 2*U, 3*U]
    b = [T+S-x for x in a]
    bases = list(map(e, a+b))
    require(all(abs(x)<rho for x in bases), "strip")
    powers = bases.copy()
    coeff = [[acb(0)]*19 for _ in a]
    for k in range(1, N+1):
        den = 1/(k*(1-powers[0])*(1-powers[4]))
        for i in range(4):
            coeff[i][k%19] += powers[i]*den
            coeff[i][-k%19] -= powers[4+i]*den
        powers = [x*y for x, y in zip(powers, bases)] if k%32 else [e((k+1)*x) for x in a+b]
    eps = 2*rho**(N+1)/((N+1)*(1-rho)**3)
    require(eps<arb("1e-49"), "tail")
    pad = acb(arb(0, eps), arb(0, eps))
    gamma = [[(sum(zeta[j*k%19]*v for k, v in enumerate(row))+pad).exp()
              for j in range(19)] for row in coeff]
    E = [x/gamma[0][0] for x in gamma[0]]
    W = [[x/row[-j] for j, x in enumerate(row)] for row in gamma[1:]]
    return lam, zeta, E, W


def main():
    ctx.prec = 300
    lam, zeta, E, W = gamma_ratios()
    for j in range(1, 19):
        require((E[j]*E[-j]).overlaps(zeta[9*j*j%19]/lam), "theta comparison")

    def h(A):
        H = [prod(E[(m-j)%19]/E[(-m-j)%19] for m in A) for j in range(19)]
        return [H[-j] if -j%19 in A else H[j] for j in range(19)]

    cnt = 0
    worst = arb(0)
    for A in combinations_with_replacement(range(1, 19), 3):
        if sum(A)%19:
            continue
        cnt += 1
        H = h(A)
        G = h([-m%19 for m in A])
        phase = 9*sum((m-n)**2 for m in A for n in A if m < n)
        D = (lam-1)**3/lam**6*zeta[phase%19]/prod(E[(-m-n)%19] for m in A for n in A)
        s2 = (lam-1)**2/lam
        F = []
        for j in range(19):
            B = sum(prod(row[(m+j)%19]*row[(m-j)%19] for m in A) for row in W)
            conv = sum(H[i]*H[(2*j-i)%19] for i in range(19))
            F.append((lam+1)*(conv-2*D/s2*G[(2*j)%19])-(lam-1)*(H[j]**2+2*B))
        for t in F:
            require(t.is_finite() and t.overlaps(F[0]), str((A, t, F[0])))
            worst = max(worst, abs(t-F[0]).upper())
    require(cnt == 60 and worst < arb("1e-40"), "expected triples or precision")
    print("PASS 60 Fourier comparisons, largest difference bounded by", worst)


if __name__ == "__main__":
    main()
