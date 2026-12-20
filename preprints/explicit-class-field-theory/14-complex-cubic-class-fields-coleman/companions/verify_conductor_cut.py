"""Finite checks for conductor_cut.tex, with python-flint 0.9.0."""
from fractions import Fraction as Q
from itertools import product
from math import gcd

from flint import acb, arb, ctx, fmpq_poly


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


def chi(n):
    return {0: 0, 1: 1, 10: -1}[pow(n, 5, 11)]


def norm(a, b, c):
    return a**3-2*a*a*c+a*b*b-3*a*b*c+a*c*c+b**3+b*c*c+c**3


def arithmetic():
    # Coefficients in L_chi(t), via the finite Hurwitz formula.
    s0 = sum(chi(k)*(Q(1, 2)-Q(k, 11)) for k in range(1, 11))
    s2 = -sum(chi(k)*(2*k**3-33*k*k+121*k) for k in range(1, 11))/Q(132)
    require((s0, s2) == (1, -3), "quadratic moments")
    x = fmpq_poly([0, 1])
    f = x**3+x-1
    # In the half coset the transverse character is -chi(2n+1).
    sh0 = sum(-chi(2*k+1)*(Q(1, 2)-Q(2*k+1, 22)) for k in range(11))
    def b3(a):
        return a**3-Q(3, 2)*a*a+a/2
    sh2 = sum(chi(2*k+1)*121*b3(Q(2*k+1, 22))/6 for k in range(11))
    require(s0+sh0 == -1 and s2+sh2 == Q(3, 4)
            and s0/12-sh0/24 == Q(1, 6)
            and (s0+sh0)/12 == Q(-1, 12), "two cosets and both transverse terms")
    cnum = 107*x*x-49*x+722
    den = 12*x*(x+2)**2
    num = (3*x+2-x*x)*(x+2)**2+9*x*x
    require((cnum*den-1452*num) % f == 0, "C polynomial")
    require(Q(3*722-2*107, 3*1452) == Q(488, 1089)
            and gcd(488, 1089) == 1, "turn")
    print("PASS Laurent moments and exact rational turn 488/1089.")

def angular():
    r = arb("0.68232780382801932736948 +/- 1e-22")
    for x, sign in ((r.lower(), -1), (r.upper(), 1)):
        require(sign*(x**3+x-1) > 0, "root bracket")
    theta = acb(-r/2, (1/r-r*r/4).sqrt())
    p = (theta+2)/(r+2)
    rho = theta/r
    require(abs(rho)*abs(p)*theta.imag > abs(theta-r), "separated triangles")
    psi = theta.arg()
    h = psi/abs(rho).log()
    c = acb(arb(1)/2, 3*h/2)
    def coefficient(t):
        return arb(1)/4+1/(6*t)-t/12+3*t/(4*(2+t)**2)
    diagonal = (coefficient(theta)+c*coefficient(r))/(1+c)
    gap = coefficient(r)-coefficient(theta).real
    imaginary = coefficient(theta).imag
    require(gap > arb("0.08") and -arb("0.11") < imaginary < 0 and h > 2,
            "diagonal sign inputs")
    require(arb("0.48492") < diagonal.real < arb("0.48493")
            and arb("0.01136") < diagonal.imag < arb("0.01137"), "diagonal")
    residue2 = 4*arb.pi()/3*(imaginary+h*gap)
    require(arb("0.82014") < residue2 < arb("0.82015"), "second derivative residue")
    s = 2/(1+c)
    residue = (1-(-2*s).exp_pi_i())/(1+c)/arb(11)**(arb(2)/3)*(r*theta-1)/(theta-r)/(1-s)
    require(abs(residue) > 0, "first residue")
    print("PASS angular bounds and diagonal turn", diagonal)


def normal(q, k):
    m = q//3
    w = [acb(2*arb(j)/m).exp_pi_i() for j in range(m)]
    character = [acb(0)]*q
    for j in range(m):
        a = pow(2, j, q)
        character[a] = character[-a] = w[k*j % m]
    phase = [acb(2*arb(j)/q).exp_pi_i() for j in range(q)]
    g = acb(0)
    u, v = [acb(0)]*q, [acb(0)]*q
    for a, b, d in product(range(q), repeat=3):
        value = character[norm(a, b, d) % q]
        g += value*phase[(3*a-2*d) % q]
        u[(a-2*b+4*d) % q] += value
        v[(-a+2*b+7*d) % q] += value
    factor = g*character[121*pow(31, -1, q) % q].conjugate()/q**3
    tol = arb(1)/10**35
    for l in range(q):
        predicted = factor*sum(character[t].conjugate()**3*phase[-t*l % q]
                               for t in range(q))
        require(abs(predicted-u[l]/q**2) < tol and abs(v[l]) < tol, ("plane", q, k, l))
    def L(d, values):
        return sum(chi(l)*values[l % d]*(arb(1)/2-arb(l)/(11*d))
                   for l in range(1, 11*d+1))
    found = L(q, u)/q**2
    if q == 9:
        expected = 6*factor
    else:
        nu = [character[t]**3 for t in range(m)]
        tau = sum(z.conjugate()*phase[3*t] for t, z in enumerate(nu))
        expected = 3*factor*tau*L(m, nu)
    require(abs(expected-found) < tol and abs(found) > tol, ("constant", q, k))


if __name__ == "__main__":
    ctx.prec = 192
    arithmetic()
    angular()
    for q in (9, 27):
        for k in range(1, q//3):
            if k % 3:
                normal(q, k)
        print(f"PASS normal sums and pole factors for all primitive even twists at {q}.")
