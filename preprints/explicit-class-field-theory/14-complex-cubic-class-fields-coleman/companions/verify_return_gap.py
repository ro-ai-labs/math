"""Finite gap tests using elliptic coordinates, with a separate Lambert comparison."""
from collections import Counter
from flint import acb, acb_series, arb, ctx


def require(test, name):
    if not test:
        raise ArithmeticError(name)


def weights(v):
    H = [1, -8, -7, 5, 9]
    polynomial = {0: 1}
    for _ in range(2*v+1):
        next_poly = Counter()
        for h, bh in polynomial.items():
            for a in H:
                next_poly[h+a] += bh
                next_poly[h-a] -= bh
        polynomial = next_poly
    b = {h: (-1)**v*x for h,x in polynomial.items() if h>0 and x}
    require(all(sum(c*h**d for h,c in b.items()) == 0
                for d in range(1,5*(2*v+1),2)), 'moments')
    return b


def steps(n):
    a,b,d = 1,0,0
    for _ in range(5*n):
        a,b,d = a+b,d,a
    return b,d


def expanded(row,h):
    a,r = divmod(h,11)
    r11 = row[11]/row[0]
    scale = row[12]/row[1]/r11
    return row[r]*r11**a*scale**(a*r+11*a*(a-1)//2)


class Prefix:
    """Balanced multiplications avoid losing circular precision in long rectangular-ball products."""
    def __init__(self):
        self.parts=[]
    def add(self,x):
        j=0
        while j<len(self.parts) and self.parts[j] is not None:
            x*=self.parts[j]
            self.parts[j]=None
            j+=1
        if j==len(self.parts):
            self.parts.append(x)
        else:
            self.parts[j]=x
    def read(self):
        ans=acb(1)
        for t in self.parts:
            if t is not None:
                ans*=t
        return ans


def lambert_check(theta,tau,P,u,v,n,score):
    """Check the elliptic score using an independent analytic expansion."""
    require(v in (0,1,2), 'finite comparison range')
    def e(w):
        return (2*acb(w)).exp_pi_i()
    q,p=e(tau),e(P)
    require(abs(q)<arb(2)/3 and abs(p)<arb(2)/3, 'Lambert radii')
    N=1000
    beta=arb(87)/100
    tail=18*(10**5+121*arb(11).sqrt())*beta**(N+1)/((N+1)*(1-beta))
    w=2*v+1
    z=e(theta**(-5*n)/11)
    if not all(abs(s)*abs(x)**(9*w)<beta for s in (q,p) for x in (z,1/z)):raise ArithmeticError("radius")
    total=acb(0)
    for d in range(1,N+1):
        a,b,y=q**d,p**d,z**d
        chi=0 if d%11==0 else (1 if (d%11 in (1,3,4,5,9)) else -1)
        W=sum(y**h-y**(-h) for h in (1,-8,-7,5,9))
        total+=(a+b)*((-1)**v*W**w-acb(0,arb(11).sqrt())*chi*11**v)/(d*(1-a)*(1-b))
    total+=acb(arb(0,tail),arb(0,tail))
    direct=total.exp()/u**(11**v)
    err=abs(score-direct)
    if not err<arb("1e-50"): raise ArithmeticError(("mismatch",v,direct,err,tail))
    print("verified independent",v,"error",err.str(8),"absolute log tail",tail.str(8),flush=True)


def check_exponents(v):
    """Check all blocked instructions against full Laurent convolution."""
    from math import isqrt, prod
    w = 2*v+1
    f = [0]*19
    for a in (1,-8,-7,5,9):
        f[9+a] += 1
        f[9-a] -= 1
    direct = weights(v)
    # state[j] = g_(s-j-1)
    state = [(-1)**v * f[0]**w] + [0]*17
    length = isqrt(w-1)+1
    for s in range(1,18*w+1,length):
        block = range(s,min(s+length,18*w+1))
        D = prod(block)
        quotients, residues = zip(*(divmod(t,D) for t in state))
        # Express D*g_i as an integer linear form on the initial state.
        rows = [[D*int(j == k) for k in range(18)] for j in range(18)]
        values = []
        for i in block:
            c = [((w+1)*j-i)*f[j] for j in range(1,19)]
            a = [sum(x*y for x,y in zip(c,col)) for col in zip(*rows)]
            require(all(x % i == 0 for x in a), 'transfer integrality')
            a = [x//(f[0]*i) for x in a]
            rows = [a]+rows[:-1]
            e,rem = divmod(sum(x*y for x,y in zip(a,residues)),D)
            require(rem == 0, 'residual exponent')
            value = e + sum(x*y for x,y in zip(a,quotients))
            h = i-9*w
            require(value == (1 if h>0 else -1)*direct.get(abs(h),0), ('exponent',v,i))
            values.append(value)
        state = (values[::-1]+state)[:18]
    print('PASS blocked exponents',v)


def check_blocks(rows, coords):
    """Compare symmetric products and halved indices with direct columns."""
    from math import prod
    def agree(x, y, label):
        require(abs(x/y-1) < arb('1e-70'), label)
    for a in range(13):
        for t in range(3,65):
            c = 1 if t%2 else 2
            k = (t+c)//2
            agree(rows[t][a]*rows[c][a],
                  rows[k][a]**2*rows[k-c][0]**2*(coords[k-c][0]-coords[k][a%11]),
                  ('halving',a,t))
        for size in (2,4,8,16,32,64):
            L = size//2
            for lo in range(1,66-size,size):
                t = lo+L-1
                left = prod(rows[j][a] for j in range(lo,lo+size))
                right = rows[t][a]**(2*L-1)*rows[t+L][a]
                for j in range(1,L):
                    right *= rows[j][0]**2 * (coords[j][0]-coords[t][a%11])
                agree(left, right, ('interval',a,size,lo))
    print('PASS 13 rows, symmetric products and halving through column 64')


def gaps(tests):
    ctx.prec = 512
    r = arb("0.68232780382801932736948 +/- 1e-22")
    for x,sgn in [(r.lower(),-1),(r.upper(),1)]:
        require(x in r and sgn*(x**3+x-1)>0,'root bracket')
    lo, hi = r.lower(), r.upper()
    for _ in range(450):
        half = (lo+hi)/2
        y = half**3+half-1
        if y>0:
            hi=half
        elif y<0:
            lo=half
        else:
            break
    r=lo.union(hi)
    theta=acb(-r/2,(1/r-r*r/4).sqrt())
    b0=theta+theta**2
    u=(b0+(-2-theta).sqrt())/2
    if abs(u)<1:
        u=b0-u
    require(abs(u)>1 and abs(u+1/u-b0)<arb('1e-95'),'quadratic root')
    tau,P,z=(2+theta)/11,(4-theta**2)/11,acb(1)/11
    delta=abs(2*P-1)
    rho=abs(theta)**(-5)
    require(9*rho**2/(11*delta)>arb('0.60') and 9*rho**3/(11*delta)<arb(1)/3,'base step')
    require(sum((arb(5)*(arb(h)/9-1)).exp() for h in (1,5,7,8,9,-1,-5,-7,-8,-9)) < arb('2.1'),'moment bound')

    def point(z0):
        pair=acb_series([z0,1],prec=2).elliptic_p(tau)
        return pair[0],pair[1]/2

    g2,g3=tau.elliptic_invariants()
    def add(Q,R):
        x,y=Q
        X,Y=R
        if Q is R:
            slope=(3*x*x-g2/4)/(2*y)
        else:
            slope=(Y-y)/(X-x)
        xsum=slope*slope-x-X
        return xsum, slope*(x-xsum)-y

    step=point(P)
    torsion=point(z)
    multiples=[None,torsion]
    for j in range(2,11):
        multiples.append(add(multiples[-1],torsion))

    def row_x(Q):
        return [Q[0]]+[add(Q,R)[0] for R in multiples[1:]]

    xP=step[0]
    xZ=torsion[0]
    X1=row_x(step)
    X2=row_x(add(step,step))
    first=[acb(1),acb(1)]
    second=[-2*step[1],xP-X1[1]]
    for r0 in range(1,12):
        first.append(first[-1]**2*(xZ-X1[r0%11])/first[-2])
        second.append(second[-1]**2*(xZ-X2[r0%11])/second[-2])

    need=set()
    params=[]
    for v in tests:
        a=9*(2*v+1)/(11*delta)
        n=1
        while a*rho**n > arb('0.60'):
            n+=1
        require(a*rho**n < arb('0.60'),'gap step')
        k,l=steps(n)
        b=weights(v)
        for h in b:
            need.update([h*k,h*l])
        params.append((v,n,k,l,b))

    saved={1:first}
    short_rows = {1:first, 2:second}
    coords = {1:X1, 2:X2}
    R=second.copy()
    ratios=[b/a for a,b in zip(first,second)]
    masks=[Prefix() for _ in range(13)]
    tracks=[Prefix() for _ in range(13)]
    strips=[Prefix() for _ in range(13)]
    for i in range(13):
        masks[i].add(ratios[i])
        tracks[i].add(R[i])
        strips[i].add(first[i]**2*R[i])
    pts=[None,step]
    last = max(need)
    for j in range(2,last+1):
        if j in need:
            saved[j]=[t.read() for t in strips]
        if j==last:
            break
        Q=pts[j//2]
        Q=add(Q,Q)
        if j%2:
            Q=add(Q,step)
        pts.append(Q)
        X=row_x(Q)
        for i in range(13):
            masks[i].add(xP-X[i%11])
            tracks[i].add(masks[i].read())
            next_R=tracks[i].read()
            strips[i].add(R[i]*next_R)
            R[i]=next_R
        if j < 64:
            short_rows[j+1] = R.copy()
            coords[j] = X
    check_blocks(short_rows,coords)

    for v,n,k,l,b in params:
        U=acb(1)
        for h,bh in b.items():
            g=(xP-X1[2*h%11])/(xP-X1[h%11]) if h%11 else -theta
            start=g*(expanded(first,2*h)/expanded(first,h))**2*expanded(second,h)/expanded(second,2*h)
            U*=(-start*expanded(saved[h*k],2*h)/expanded(saved[h*l],-h))**bh
        score=U/u**(11**v)
        lambert_check(theta,tau,P,u,v,n,score)
        require(score.real>arb('0.98') and abs(score-1)<arb('0.01'),('gap',v,score))
        print('PASS',v,'n',n,'k',k,'-l',l,'relative score',score.str(30), flush=True)


if __name__=='__main__':
    for index in (0,1,2,5,11,25):
        check_exponents(index)
    gaps([0,1,2])
