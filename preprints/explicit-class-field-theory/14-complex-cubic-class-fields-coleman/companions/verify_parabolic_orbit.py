"""Fix the finite root-of-unity ambiguities in the parabolic orbit formula."""
from flint import acb, arb, ctx

def require(test, label):
    if not test:
        raise ArithmeticError(label)

def root():
    r = arb(2)/3
    for _ in range(6):
        r -= (r**3+r-1)/(3*r**2+1)
    r += arb(0,abs(r**3+r-1))
    require(r.lower()**3+r.lower() < 1 < r.upper()**3+r.upper(), "root bracket")
    return acb(-r/2,(1/r-r*r/4).sqrt())

def logs(t, p, zeta):
    # log Gamma(t+j/11;t,p) on the product branch
    q, r = (2*t).exp_pi_i(), (2*p).exp_pi_i()
    N = 2048
    rho = arb(97)/100
    require(abs(q)<rho and abs(r)<rho, "nomes")
    err = 2*rho**(N+1)/((N+1)*(1-rho)**3)
    require(err<arb(10)**(-24), "tail")
    out = [acb(0)]*11
    qn, rn = q, r
    for n in range(1,N+1):
        den = n*(1-qn)*(1-rn)
        for j in range(11):
            out[j] += (qn*zeta[n*j%11]-rn*zeta[-n*j%11])/den
        qn, rn = q**(n+1), r**(n+1)
    return [x+acb(arb(0,err),arb(0,err)) for x in out]

def check():
    ctx.prec = 192
    zeta = [(acb(2*j)/11).exp_pi_i() for j in range(11)]
    t = root()
    lam = t**5
    T = (lam-1)/11
    L = logs((2+t)/11,(4-t*t)/11,zeta)
    M = logs(T,T/lam,zeta)
    chi = [0]+[1 if pow(j,5,11)==1 else -1 for j in range(1,11)]
    D = -sum(chi[j]*L[j] for j in range(1,11))
    for j in range(1,11):
        Z = -lam.sqrt()*(M[j]-M[0]+chi[j]*D/2).exp()
        require(abs(Z-zeta[(3*j**3+8*j*j+9*j)%11]) < arb(10)**(-19), "label %d"%j)
    require(0<D.imag<arb.pi() and D.real>0, "root selection")
    require(abs(zeta[2]*(M[10]-M[1]).exp()-D.exp()) < arb(10)**(-19),
            "signed base ratio")
    moment = sum(zeta[-(3*j**3+8*j*j+9*j)%11]*(M[j]-M[0]).exp()
                 for j in range(1,11))
    require(abs(lam*moment**2-25*(2+D.exp()+(-D).exp())) < arb(10)**(-17),
            "moment normalization")
    print("All ten signs and roots of unity certified.")

if __name__ == "__main__":
    check()
