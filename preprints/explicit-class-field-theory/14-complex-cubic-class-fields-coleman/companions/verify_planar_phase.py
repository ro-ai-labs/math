"""Exact coefficient checks and an independent planar product for Paper 14.

The coordinates (m,k,n) stand for (m+k*tau+n*P)/(11R).
"""
from collections import defaultdict
from itertools import product
from flint import acb, arb, ctx


def require(test, label):
    if not test:
        raise ArithmeticError(label)


def clean(c):
    return {k: v for k,v in c.items() if v}


def weights(v):
    row = {0: (-1)**v}
    for _ in range(2*v+1):
        more = defaultdict(int)
        for h,a in row.items():
            for j in (1, -8, -7, 5, 9):
                more[h+j] += a
                more[h-j] -= a
        row = clean(more)
    for t in range(11):
        chi = 0 if not t else 1 if pow(t,5,11)==1 else -1
        require(sum(a for h,a in row.items() if h%11==t)==chi*11**v, "character")
    return row


def add(x,y):
    return tuple(a+b for a,b in zip(x,y))


def mul(x):
    m,k,n=x
    return -2*m-n,11*m+2*k+5*n,-k


def run(n):
    return ((i,1) for i in range(n)) if n>=0 else ((i,-1) for i in range(n,0))


def shifts(R,j):
    if R==1:
        return {(0,0,0)}
    out = set()
    for b,c,d in product(range(R), repeat=3):
        x,y,z = -b+2*c+5*d,-c-2*d,d
        norm = x**3-2*x*x*z+x*z*z+x*y*y-3*x*y*z+y**3+y*z*z+z**3
        if 11*norm%R in {pow(2,j,R),-pow(2,j,R)%R}:
            out.add((11*d,-11*b,11*c))
    require(out, "empty bin")
    return out


def strip_rows(R,j,v):
    shifts_y = shifts(R,j)
    A = weights(v)
    L = 11*R
    C1, Ct, diff = (defaultdict(int) for _ in range(3))
    correction = 0
    for s in shifts_y:
        m,k,n = mul(s)
        s2 = (m%L, -((-k)%L), n%L)
        require(s2 in shifts_y and n==s2[2], "theta on labels")
        i0, i1 = (m-s2[0])//L, (k-s2[1])//L
        for h,a in A.items():
            t = add(s, (R*h,0,0))
            diff[t] += a
            diff[mul(t)] -= a
            if s==(0,0,0) and h%11==0 and h<0:
                correction += a
            # (X^h-X^(-2h))/(1-X^11), after subtraction of
            # the common representative of each residue.
            for u,sign in ((h,1),(-2*h,-1)):
                for l,f in run(u//11):
                    C1[add(s2,((u%11)*R+l*L,0,0))] -= a*f*sign
            for l,f in run(h):
                Ct[add(s2,(-2*h*R,l*L,0))] += a*f
            for l,f in run(i0):
                C1[add(s2,(-2*h*R+l*L,h*L,0))] += a*f
            for l,f in run(i1):
                Ct[add(s2,(-2*h*R+i0*L,(h+l)*L,0))] += a*f
    for row,step in ((C1,(L,0,0)),(Ct,(0,L,0))):
        for t,a in row.items():
            diff[t] -= a
            diff[add(t,step)] += a
    require(not clean(diff), "exact factorization")
    # A backward difference selects the half-open positive window.
    def back(row,h):
        return {add(t,h):-a for t,a in clean(row).items()}
    return back(C1,(L,0,0)),back(Ct,(0,L,0)),correction


def fold(rows):
    C1,Ct,corr = rows
    result = defaultdict(int)
    for row,shifts_ in ((C1,range(5)),(Ct,(0,))):
        for (m,k,n),a in row.items():
            for j in shifts_:
                # A base term (m,k,n) divided by 11*tau.
                x,y,z = 5*m+k+2*n-11*j, -2*m-n, m
                if j==4:
                    for _ in range(6):
                        x,y,z = x+y,z,x  # divide by theta
                result[(x,y,z)] += a
    return clean(result),corr


def multiply(x,y):
    a,b,c=x
    d,e,f=y
    h=b*f+c*e
    return a*d+h,a*e+b*d-h+c*f,a*f+b*e+c*d-c*f


def moment_order(row,d):
    total = [[0,0,0] for _ in range(d+1)]
    for x,a in row.items():
        p=(a,0,0)
        for sums in total:
            for j in range(3):
                sums[j] += p[j]
            p=multiply(p,x)
    require(not any(any(x) for x in total[:-1]), "lower moments")
    require(any(total[-1]), "leading moment")
    return total[-1]


def roots():
    r = arb(2)/3
    for _ in range(7):
        r -= (r**3+r-1)/(3*r**2+1)
    r += arb(0,abs(r**3+r-1))
    require(r.lower()**3+r.lower()<1<r.upper()**3+r.upper(),"real cubic")
    t=acb(-r/2,(1+3*r*r/4).sqrt())
    return r,t


def evaluate(t,x):
    return x[0]+x[1]*t+x[2]*t*t


def tree(values):
    while len(values)>1:
        if len(values)%2:
            values.append(acb(1))
        values=[x*y for x,y in zip(values[::2],values[1::2])]
    return values[0] if values else acb(1)


def model_points(r,t,R):
    # For |w| <= R the imaginary part gives |b-r*c| <= R/Im t.
    # Subtracting the real conjugate bounds |c| by R for R>=10.
    require(R>=10 and arb("0.68")<r<arb("0.69") and t.imag>arb("1.16"),"box")
    for c in range(-R,R+1):
        for b in range(-2*R,2*R+1):
            m=-int((b*r+c*r*r).floor().unique_fmpz())
            w=m+b*t+c*t*t
            if abs(w)>R:
                continue
            require(abs(w)<=R,"disk boundary")
            yield (11*m,11*b,11*c),w


def test_product():
    ctx.prec=240
    r,t=roots()
    rows=strip_rows(1,0,1)
    fm,correction=fold(rows)
    require(correction==9,"punctured exponent")
    points=[(x,evaluate(t,x)/11,a) for x,a in fm.items()]
    # Check scaling factors on the collision terms in all six copies.
    for j in range(6):
        signed=0
        for (m,k,n),a in (rows[0] if j<5 else rows[1]).items():
            if m%11 or k%11 or n%11:
                continue
            b=((5-2*r+r*r)*m+k+(2-r)*n)/11
            lo,hi=((j,j+1) if j<4 else (4,5-2*r+r*r) if j==4 else (0,1))
            if lo<=b<hi:
                signed+=a
        require(signed==(-18,0,0,0,0,18)[j],"collision scaling")
    # For |w|>=N, the absolute log tail from d on is bounded by the
    # dyadic packing estimate. A common cutoff of 248 is enough.
    def tail(N,d):
        total=arb(0)
        for x,u,a in points:
            y=abs(u)/N
            require(y<1,"log disk")
            total+=abs(a)*y**d/(1-y)
        return (4*N+1)**2 * total / (d*(1-arb(2)**(2-d)))
    schedule=[(40,84),(55,44),(85,31),(135,22),(248,14)]
    err=sum(tail(N,d) for N,d in schedule)
    require(err<arb('3e-8'),"tail estimate")
    moments=[acb(0)]*84
    for x,u,a in points:
        z=u**13*a
        for n in range(14,84):
            z=z*u
            moments[n]+=z
    totals=[acb(0)]*84
    inner=[]
    count=0
    for key,w in model_points(r,t,schedule[-1][0]):
        count+=1
        z=abs(w)
        if z<40:
            inner.append(tree([(w-u)**a for x,u,a in points if x!=key]))
            continue
        d=next(d for N,d in reversed(schedule) if z>=N)
        inv=1/w
        z=inv**13
        for n in range(14,d):
            z=z*inv
            totals[n]+=z
    logtail=-sum(totals[n]*moments[n]/n for n in range(14,84))
    value=t**correction*tree(inner)*(logtail+acb(arb(0,err),arb(0,err))).exp()
    # Direct comparison to the Lambert definition.
    tau,P=(2+t)/11,(4-t*t)/11
    q,s=(2*tau).exp_pi_i(),(2*P).exp_pi_i()
    N=512
    rho=arb("0.8")
    require(max(abs(q),abs(s))<rho,"Lambert decay")
    L=acb(0)
    for n in range(1,N+1):
        a,b=q**n,s**n
        chi=0 if not n%11 else 1 if pow(n,5,11)==1 else -1
        L+=chi*(a+b)/(n*(1-a)*(1-b))
    e=2*rho**(N+1)/((N+1)*(1-rho)**3)
    target=(acb(0,11*arb(11).sqrt())*(L+acb(arb(0,e),arb(0,e)))).exp()
    require(abs(value/target-1)<arb('4e-8'),"independent planar product")
    print("PASS independent planar product",count,"points,",len(inner),"in inner disk")
    print("Relative discrepancy bounded by", abs(value/target-1).upper().str(7))


def main():
    for v in range(4):
        row,c=fold(strip_rows(1,0,v))
        moment_order(row,4+10*v)
        print("PASS base",v,len(row),"factors,",c,"correction")
    for j in range(3):
        a,b,c=strip_rows(9,j,0)
        require(not c and all(any(y%99 for y in x) for row in (a,b) for x in row),
                "positive-layer support")
        print("PASS conductor nine",j,len(a),len(b))
    test_product()


if __name__=="__main__":
    main()
