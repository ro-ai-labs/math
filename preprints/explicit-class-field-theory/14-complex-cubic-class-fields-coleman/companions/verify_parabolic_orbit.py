"""Certify the labels, shift matrix, theta segments and full pole sequence."""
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

def poles(lam, zeta):
    # The divisor of A, in its t coordinate. Values outside this box have
    # either imaginary part > 1/2 in modulus, or real part > 1/2 in modulus.
    T, S = (lam-1)/11, (1-1/lam)/11
    t0 = -2-lam
    require(abs(lam)>arb("2.6") and abs(T)<1 and abs(S)<arb("0.2"), "scale")
    require((11*T).imag>arb("0.36") and (11*S).imag>arb("0.054"), "divisor bounds")
    for a in range(2):
        for b in range(10):
            for j in (0,4):
                for h in range(-10,11):
                    u = 1-j + 11*(a*T+(b+1)*S+h)
                    v = 1-j + 11*(-(a+1)*T-b*S+h)
                    if (a,b,j,h) == (0,1,4,0):
                        require(abs(u)<arb("0.263") and abs(lam*u-t0)<arb("1e-40"),
                                "first divisor")
                    else:
                        require(abs(u)>arb("0.5"), "positive divisor")
                    require(abs(v)>arb("0.5"), "negative divisor")
    q, r = (2*T).exp_pi_i(), (2*S).exp_pi_i()
    N = 4096
    m = 14
    rho = arb(97)/100
    require(max(abs(q),abs(r))<rho, "nomes")
    v = 2*acb(0,arb.pi())*t0/11
    sums = [acb(0)]*(m+1)
    for n in range(1,N+1):
        qn, rn = q**n, r**n
        x = qn*(zeta[(3*n)%11]-zeta[-n%11])
        y = rn*(zeta[(-3*n)%11]-zeta[n%11])
        power = 1/(n*(1-qn)*(1-rn))
        for j in range(1,m+1):
            power = power*v*n/j
            sums[j] += power*(x-(-1)**j*y)
    bound = arb(0)
    factor = arb(1)
    for j in range(1,m+1):
        factor *= abs(v)*(N+1)/j
        ratio = rho*(1+arb(1)/(N+1))**(j-1)
        require(ratio<1, "geometric tail")
        err = 4*rho**(N+1)*factor/((N+1)*(1-rho)**2*abs(lam**j-1)*(1-ratio))
        term = -sums[j]/(lam**j-1)-arb(1)/j
        bound += abs(term)+err
    require(bound<arb("0.656"), "low logarithmic coefficients")
    tail = 40*arb("0.526")**11/(15*(1-arb("0.526")))
    require((bound+tail).exp()<arb("1.94"), "all Taylor coefficients survive")
    print("Sum of absolute logarithmic coefficients through 14 <=",bound.upper().str(12))


def blocks(T, S, lam, zeta, E4):
    # Compare consecutive theta segments with an independent log Gamma series
    # inside its open strip. Both infinite tails are bounded in absolute value.
    q, r = (2*T).exp_pi_i(), (2*S).exp_pi_i()
    qs = [q**i for i in range(385)]
    require(abs(q)<arb("0.82"), "theta decay")
    tw = zeta[4]
    m, n = 0, 1
    for k in range(1,4):
        b = 3*m+(m+1)*(4*n+m)
        value = zeta[b%11]
        for j in range(m+1,n+1):
            x = (-2*j*S).exp_pi_i()
            y = tw*x
            require(max(abs(x),abs(y),abs(1/x),abs(1/y)) < 4, "theta range")
            steps = [((1-x*qs[h])*(1-qs[h+1]/x)
                      / ((1-y*qs[h])*(1-qs[h+1]/y))) for h in range(384)]
            while len(steps) > 1:
                if len(steps)%2:
                    steps.append(acb(1))
                steps = [a*b for a,b in zip(steps[::2],steps[1::2])]
            value *= steps[0]
        # Bound |log(1-z)| by 2|z| for |z| <= 1/2.
        err = 32*(n-m)*arb("0.82")**384/(1-arb("0.82"))
        value *= acb(arb(0,err),arb(0,err)).exp()
        z = (lam**(-k)-1)/11
        x = (2*z).exp_pi_i()
        f = q*x
        g = r/x
        rho = arb("0.994")
        require(max(abs(f),abs(g),abs(tw*f),abs(g/tw),abs(q),abs(r))<rho,
                "shifted strip")
        N = 12000
        total = acb(0)
        for j in range(1,N+1):
            total += ((zeta[4*j%11]-1)*f**j-(zeta[-4*j%11]-1)*g**j) / (
                j*(1-q**j)*(1-r**j))
        err = 4*rho**(N+1)/((N+1)*(1-rho)**3)
        check = (total+acb(arb(0,err),arb(0,err))).exp()/E4
        require(abs(value/check-1)<arb("1e-18"), "theta segment %d"%k)
        m,n = n, (6,41,277)[k-1]
    print("Three consecutive theta segments certified.")


def shift_rank():
    # 2 has exact order 11 modulo 23. A nonzero minor after reduction
    # proves that the original cyclotomic integer determinant is nonzero.
    matrix = [[pow(2, 5*n*j*j+4*n*(n+1)*j, 23)
               for j in range(1,11)] for n in range(11)]
    for j in range(1,11):
        for n in range(11):
            rhs = 4*((n+6+4*j)**3-(n+6)**3-(6+4*j)**3+6**3)
            require((rhs-5*n*j*j-4*n*(n+1)*j)%11==0, "circulant shift")
    for j in range(10):
        require(sum(pow(2,4*(n+6)**3,23)*matrix[n][j] for n in range(11))%23==0,
                "left relation")
    for j in range(10):
        k = next(i for i in range(j,10) if matrix[i][j]%23)
        matrix[k],matrix[j] = matrix[j],matrix[k]
        inv = pow(matrix[j][j],-1,23)
        for i in range(j+1,10):
            c = matrix[i][j]*inv
            matrix[i] = [(x-c*y)%23 for x,y in zip(matrix[i],matrix[j])]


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
    poles(lam, zeta)
    shift_rank()
    blocks(T, T/lam, lam, zeta, (M[4]-M[0]).exp())
    print("All ten signs and roots of unity certified.")

if __name__ == "__main__":
    check()
