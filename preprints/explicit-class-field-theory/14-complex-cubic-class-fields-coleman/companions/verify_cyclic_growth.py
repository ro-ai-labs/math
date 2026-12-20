"""Certify S_n(A) != S_n(-A) for n >= 2 prime to 19, using python-flint 0.9.0."""

from flint import acb, acb_poly, arb, ctx

from verify_sextic_elimination import check, determinant, h


A = (1, 1, -2)
NEG = tuple(-m for m in A)
CUTOFF = 230


def roots(coeffs):
    # Coefficients in ascending order. Acb isolates all roots or raises.
    zs = acb_poly(coeffs).roots(tol=arb("1e-50"), maxprec=512)
    check(len(zs) == len(coeffs)-1, "root count")
    return zs


def embedding():
    beta, = [b for b in roots([-1, -1, 0, 1]) if b.imag < 0]
    lam = beta**2 + beta - 3
    trace = 2*beta**2 - 2*beta - 1
    xs = roots([lam, -trace, 1])
    x, = [z for z in xs if abs(z**2/lam) > 1]
    check(any(abs(z**2/lam) < 1 for z in xs), "other quadratic root")
    return lam, x


def spectrum(lam, x, zeta):
    def value(exponents):
        a, b = exponents
        return lam**a * x**b

    rows = {B: [value(h(B, i)) for i in range(19)] for B in (A, NEG)}

    def trace(B, r):
        return sum(v*zeta[r*i % 19] for i, v in enumerate(rows[B]))/(lam-1)

    eigenvalues = {A: [], NEG: []}
    large = []
    for B, C in ((A, NEG), (NEG, A)):
        check(all(abs(rows[B][i]) < 4 for i in (0, 3)), ("row", B))
        d = value(determinant(B))/lam
        for r in range(1, 10):
            coeffs = [-d, lam*d*trace(C, r), -trace(B, r), 1]
            for alpha in roots(coeffs):
                check(abs(alpha) < 4, ("unscaled", B, r))
                size = 100*abs(lam*alpha)
                if size > 1163:
                    large.append((B, r))
                    R = abs(lam*alpha)
                else:
                    check(size < 1121, ("scaled", B, r))
                eigenvalues[B].append((r, alpha))
    check(large == [(A, 8)], "unique dominant root")
    return rows, eigenvalues, R


def main():
    ctx.prec = 320
    lam, x = embedding()
    zeta = [(2*acb(i)/19).exp_pi_i() for i in range(19)]
    weight = [2-2*z.real for z in zeta]
    check(all(10*w > 1 and w < 4 for w in weight[1:]), "Fourier weights")
    rows, eigenvalues, R = spectrum(lam, x, zeta)

    def power_sum(B, n):
        total = sum(weight[3*r*n % 19]*alpha**n for r, alpha in eigenvalues[B])
        return (lam**n-1)*total/19 - rows[B][0]**n + rows[B][3]**n

    count = 0
    W = {A: {1: acb(0)}, NEG: {1: acb(0)}}
    for n in range(2, CUTOFF):
        if n % 19:
            S = {B: power_sum(B, n) for B in (A, NEG)}
            check(abs(S[A]-S[NEG]) > 8, ("finite", n))
            for B in (A, NEG):
                v = W[B]
                old = sum(d*w**(n//d) for d, w in v.items() if n % d == 0)
                v[n] = (S[B]-old)/n
                check(4*n*abs(v[n]) < R**n, ("Witt size", n, B))
            check(abs(W[A][n]-W[NEG][n]) > 0, ("Witt distinct", n))
            count += 1

    # Multiply the difference by 19. Besides the dominant term there are
    # 53 scaled roots, 54 unscaled roots and four row terms of weight 19.
    # After division by 11.63**n both upper bounds decrease with n.
    n = CUTOFF
    check(1163**n > 20*(4*53*1121**n + (4*54 + 4*19)*400**n), "tail")
    print(f"PASS unique dominant root at (A, 8), {count} finite trace and Witt cases, tail n >= {n}")


if __name__ == "__main__":
    main()
