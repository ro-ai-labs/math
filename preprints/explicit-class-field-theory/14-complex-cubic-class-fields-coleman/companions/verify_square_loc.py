"""Check 33 fixed points against all ten characteristic polynomials in Acb.

Certify the embedding directly from the defining gamma quotient.
Separately compare the two trace formulas without using algebraicity.
"""
from flint import acb, arb, ctx


def require(test, name):
    if not test:
        raise ArithmeticError(name)


def theta():
    r = arb(2)/3
    for _ in range(6):
        r -= (r**3+r-1)/(3*r*r+1)
    r += arb(0, abs(r**3+r-1))
    require(r.lower()**3+r.lower() < 1 < r.upper()**3+r.upper(), "cubic root")
    return acb(-r/2, (1/r-r*r/4).sqrt())


def e(z):
    return (2*acb(z)).exp_pi_i()


def pad(u, err):
    return u + acb(arb(0, err), arb(0, err))


def lambert_half(th):
    u, v = e((2+th)/11), e((4-th*th)/11)
    r, n = arb("0.70"), 512
    require(abs(u)<r and abs(v)<r, "base nomes")
    total = acb(0)
    for k in range(1, n+1):
        if k % 11:
            char = 1 if k % 11 in (1, 3, 4, 5, 9) else -1
            q, p = u**k, v**k
            total += char*(p+q)/(k*(1-p)*(1-q))
    err = 2*r**(n+1)/((n+1)*(1-r)**3)
    return (-acb(0, arb(11).sqrt()) * pad(total, err)/2).exp()


def gamma_shifts(T, S, zeta, x):
    # Evaluate all H(x+j/11) from log G(x+j/11+S).
    r, n = arb("0.97"), 5120
    q, p, a, b = e(T), e(S), e(S+x), e(T-x)
    require(max(abs(q), abs(p), abs(a), abs(b))<r, "H nomes")
    A = [2*(zeta[j]-zeta[-j])+zeta[-2*j % 11]-zeta[2*j % 11]
         for j in range(11)]
    sums = [acb(0)]*11
    for k in range(1, n+1):
        c = A[k % 11]/(k*(1-p**k)*(1-q**k))
        sums[k % 11] += c*a**k
        sums[-k % 11] += c*b**k
    err = 12*r**(n+1)/((n+1)*(1-r)**3)
    require(err<arb("1e-64"), "H remainder")
    return [pad(sum(zeta[j*k % 11]*v for k, v in enumerate(sums)),err).exp()
            for j in range(11)]


def select_embedding(T, S, z):
    q, p, b, n = e(T), e(S), arb(97)/100, 512
    require(abs(q) < b and abs(p) < b, "nome bounds")
    partial = sum((z(-k)-z(k))*(q**k+p**k)/(k*(1-q**k)*(1-p**k))
                  for k in range(1, n+1))
    require(arb("0.2788") < partial.real < arb("0.2790"), "real part")
    tail = 4*b**(n+1)/((n+1)*(1-b)**3)
    require(tail < arb("0.00005") and partial.real > tail, "tail bound")
    print("PASS log |V| > 0, real part through 512 terms",
          partial.real.str(12), "tail at most", tail.upper().str(7))


def main():
    ctx.prec = 256
    th = theta()
    lam = th**5
    T, S, a = (lam-1)/11, (1-1/lam)/11, arb(1)/11
    zeta = [e(j*a) for j in range(11)]
    z = lambda j: zeta[j % 11]
    select_embedding(T, S, z)
    H = gamma_shifts(T, S, zeta, 0)
    H1 = gamma_shifts(T, S, zeta, (10*a+T-2*S)/3)
    H2 = gamma_shifts(T, S, zeta, (-a+2*T-S)/3)
    h = [z(-8)*H[-j if j in (10,2) else j] for j in range(11)]
    root = lambert_half(th)
    for r in range(1,11):
        diagonal = sum(z(2*r*j)*h[j]**2 for j in range(11))
        new = sum(z(r*(2*j+3)-16)*H1[j]*H2[j] for j in range(11))
        loc = (lam-1)/(lam+1)*(diagonal+2*new)
        c = [z(j*r)+z(-j*r) for j in range(6)]

        def trace(w):
            return (w**-6+c[1]*lam*w**4-c[2]*lam.sqrt()*w
                    +c[3]*w**-4+c[4]+c[5]*w**2)

        char = trace(root)**2+2*(lam-1)/lam.sqrt()*root**9*trace(1/root)
        err = abs(loc-char)
        require(loc.overlaps(char) and err < arb("1e-58"), "fixed-point identity")
        print(r, loc.str(13), err.str(6))


if __name__ == "__main__":
    main()
