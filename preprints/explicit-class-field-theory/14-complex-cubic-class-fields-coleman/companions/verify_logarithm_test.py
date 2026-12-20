"""Finite separation in the discriminant -31 rank-two period test."""
from math import isqrt
from fractions import Fraction
from flint import acb, arb, ctx


def require(x, reason):
    if not x:
        raise ArithmeticError(reason)


def pell_pair(t, w):
    trace = (20 - 13*t - 22*t*t + (-1 + 3*t*t)*w + (-7 + 5*t + 7*t*t)*w*w)
    coeff = (4 - 19*t + 17*t*t + (2*t - 3*t*t)*w + (-2 + 7*t - 6*t*t)*w*w)
    return trace, coeff


def coefficients(N):
    # Half the difference of the two theta series, twisted by eta_{-11}.
    a = [0]*(N+1)
    for A, C, sign in ((1, 8, 1), (2, 4, -1)):
        xmax, ymax = isqrt(4*C*N//31), isqrt(4*A*N//31)
        for x in range(-xmax, xmax+1):
            for y in range(-ymax, ymax+1):
                n = A*x*x+x*y+C*y*y
                if 1 <= n <= N:
                    a[n] += sign
    for n in range(1, N+1):
        require(a[n] % 2 == 0, "odd theta coefficient")
        sign = 0 if n % 3 == 0 or n % 11 == 0 else (1 if pow(n, 5, 11) == 1 else -1)
        a[n] = sign*a[n]//2
    return a


def stark_unit():
    den = 2**700
    lo, hi = 0, den
    while hi-lo>1:
        mid=(lo+hi)//2
        if mid**3 + mid*den**2 < den**3:
            lo=mid
        else:
            hi=mid
    r=arb(lo,1)/den
    t=acb(-r/2,(1+3*r*r/4).sqrt())
    d=(-2-t).sqrt()
    if abs(t+t*t+d)<2:
        d=-d
    require(abs(t+t*t+d)>2,"orientation")
    z=acb(0)
    for j in range(3):
        w=2*(2*arb.pi()*pow(2,j,9)/9).cos()
        trace, coeff=pell_pair(t,w)
        z+=4*omega**j*abs((trace+d*coeff)/2).log()
    return z


def cyclotomic():
    A=99*arb(31).sqrt()/(2*arb.pi())
    N=36000
    a=coefficients(N)
    label={s*pow(2,j,9)%9:j for j in range(3) for s in (-1,1)}
    samples=[arb(0)]*3
    sums=[arb(0)]*3
    ints=[arb(0)]*3
    for n in range(1,N+1):
        if not a[n]:
            continue
        i=label[n%9]
        v=a[n]*(-n/A).exp()
        samples[i]+=v
        sums[i]+=v*A/n
        ints[i]+=a[n]*(n/A).expint(1)
    q=(-1/A).exp()
    tail=q**(N+1)/(1-q)
    errg=(N+1+q/(1-q))*tail
    errs=A*tail
    require(errg<arb('1e-169') and errs<arb('1e-171'),'Mellin tails')
    def combine(values,err):
        a,b,c=values
        return a+b*omega+c*omega.conjugate()+acb(arb(0,err),arb(0,err))
    g=combine(samples,errg)
    require(abs(g)>arb('0.01'),'theta nonzero')
    epsilon=g/g.conjugate()
    return 2*(omega**2-1)*(combine(ints,errs)+epsilon*combine(sums,errs).conjugate())


def gap(x,Q,error):
    left=Fraction(int((x*10**165).floor().unique_fmpz()),10**165)
    t=left.limit_denominator(Q)
    a,b=t.numerator,t.denominator
    e=1 if t<left else -1
    d=(-e*pow(a,-1,b))%b
    d+=((Q-d)//b)*b
    c=(a*d+e)//b
    if e<0:
        a,b,c,d=c,d,a,b
    require(0<b<=Q and 0<d<=Q and b+d>Q,"Farey denominators")
    require(b*c-a*d==1,"Farey adjacent")
    require(x-arb(a)/b>error and arb(c)/d-x>error,"Farey separation")
    print("   log10 distance to closest rational:",(min(x-arb(a)/b,arb(c)/d-x).log()/arb(10).log()).str(12))


def dirichlet():
    modulus=9*341
    labels={s*pow(2,j,9)%9:j for j in range(3) for s in (-1,1)}
    v=[arb(0)]*3
    for a in range(1,modulus):
        if not (a%3 and a%11 and a%31):
            continue
        sign=1 if (pow(a,5,11)==1)==(pow(a,15,31)==1) else -1
        v[labels[a%9]]+=sign*(2*(a*arb.pi()/modulus).sin()).log()
    return sum(omega**j*x for j,x in enumerate(v))


def main():
    X=stark_unit()
    Y=cyclotomic()
    print("X =",X.str(16),"Y =",Y.str(16),"|Y|^2 =",(abs(Y)**2).str(15))
    require(abs(Y)**2<66200,"derivative norm")
    targets = [X/X.conjugate(),Y/Y.conjugate(),X*Y/(X*Y).conjugate()]
    for target, digits in zip(targets, (154, 154, 154)):
        print("target",target.str(16))
        require(1+target.real>arb("0.28"),"denominator")
        slope=target.imag/(arb(3).sqrt()*(1+target.real))
        gap(slope,isqrt(12*414*10**150),arb(1)/10**digits)
    H=dirichlet()
    print("H =",H.str(16))
    for target in [H/H.conjugate(),X*H/(X*H).conjugate()]:
        print("target",target.str(16))
        require(1+target.real>arb("0.02"),"denominator")
        slope=target.imag/(arb(3).sqrt()*(1+target.real))
        gap(slope,isqrt(12*10**150),arb('1e-152'))
    print("PASS")
if __name__=="__main__":
    ctx.prec=768
    omega=acb(-1,arb(3).sqrt())/2
    main()
