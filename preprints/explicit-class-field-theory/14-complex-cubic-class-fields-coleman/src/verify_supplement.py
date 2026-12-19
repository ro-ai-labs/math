"""Supplementary Paper 14 checks. Run with python-flint 0.9.0, Python 3.10+.

Place beside verify_paper14.py. Default does exact calculations. --full adds
numerical D=-23 signed Fourier comparisons through R=27 at 660 target bits.
"""
import argparse
from decimal import Decimal, ROUND_CEILING
import math
from math import gcd
from flint import acb, arb, ctx, fmpz_poly as P, fmpz
import verify_deg162_and_coleman41 as p31
import verify_inert3_and_twists as p23
from verify_bcg_elliptic_gamma import BEZOUT_A, BEZOUT_B, eval_algebraic_Vn


def fmt_up(x, sig=4):
    d = Decimal(str(x))
    if d == 0:
        return "0.000e+00"
    exp = d.adjusted()
    q = Decimal(1).scaleb(exp - sig + 1)
    rounded = d.quantize(q, rounding=ROUND_CEILING)
    return f"{rounded:.{sig - 1}e}"

if not __debug__:
    raise RuntimeError("Run without -O or PYTHONOPTIMIZE")

w = P([0, 1])


def sub(a, b):
    return [x-y for x, y in zip(a,b,strict=True)]


def scale(n,a):
    return [n*x for x in a]


def comp(a, x, g):
    return [f(x) % g for f in a]


def mul(a,b,g,sign):
    # theta^3 = 1 + sign * theta
    c = [P([]) for _ in range(5)]
    for i,u in enumerate(a):
        for j,v in enumerate(b):
            c[i+j] += u*v
    for i in (4,3):
        c[i-3] += c[i]
        c[i-2] += sign*c[i]
    return [p%g for p in c[:3]]


def check_tower(disc):
    if disc == -31:
        sign,delta,base,src=-1,(-2,-1,0),(0,1,1),p31
    else:
        sign,delta,base,src=1,(-4,1,1),(0,0,1),p23

    def const(x):
        return [P([i]) for i in x]

    D = const(delta)
    one = const((1,0,0))

    def prod(x,y):
        a,b = x[:3], x[3:]
        c,d = y[:3], y[3:]
        return sub(times(a,c),scale(-1,times(D,times(b,d)))) + sub(times(a,d),scale(-1,times(b,c)))

    def times(a,b):
        return mul(a,b,g,sign)

    g = w+1
    v = const(base)+one
    prev = prod(v,v)
    if disc == -31:
        # Keep 4 A_0, with A_0=u^4.
        prev = prod(prev,prev)
        assert all(int(x[0])%4==0 for x in prev)
        prev = [x//4 for x in prev]
    suffix = "D"+str(-disc)
    for m in (3,9):
        g = p31.minpoly_w(m)
        T,b = [p31.vec_to_triples(getattr(src,f"{letter}{m}_{suffix}"),m)
               for letter in ("T","b")]
        assert sub(times(T,T),times(D,times(b,b))) == scale(4,one)
        A = prod(T+b,T+b)  # 4 A_n
        sig = w
        for _ in range(m//3):
            sig = (sig**2-2)%g
        assert sig!=w and sig(sig(sig))%g==w
        assert (sig**3-3*sig-(w**3-3*w))%g==0
        A1 = comp(A,sig,g)
        A2 = comp(A1,sig,g)
        assert prod(prod(A,A1),A2) == scale(16,comp(prev,w**3-3*w,g))
        prev = A
        # Find a split-prime certificate independently of the Lean definition.
        for p in range(1+3*m,100000,3*m):
            if not fmpz(p).is_prime(): continue
            roots = [r for r in range(p) if (r**3-sign*r-1)%p==0]
            if len(roots)!=3: continue
            ds = [[s for s in range(p) if (s*s-sum(d*r**i for i,d in enumerate(delta)))%p==0] for r in roots]
            if any(len(pair)!=2 for pair in ds): continue
            ws = [x for x in range(p) if g(x)%p==0]
            assert len(ws)==m
            vals = {int(sum(f(x)*r**(i%3)*s**(i//3) for i,f in enumerate(A))*pow(4,-1,p)%p)
                    for x in ws for r,pair in zip(roots,ds) for s in pair}
            if len(vals)==6*m:
                print(f"D={disc}, m={m}, Pell, norm and {6*m} distinct values modulo {p}")
                break
        else:
            raise ArithmeticError("no split prime found")


def check_heights():
    T,b,g=p31.decompress_T27_b27()
    C=[P([2]),w]
    for _ in range(2,81):
        C.append((w*C[-1]-C[-2])%g)
    C[0]=P([1])
    # eta_k^2=(2-C_{2^k})/(2-w).  Use the unit identity
    # eta_k = product_{i=0}^{k-1} C_{2^{i-1}} and exact inverses.
    tail=P(g.coeffs()[1:])
    eta=U=P([1])
    exps=[-4,-24,25,-9,-15,20,-6,-25,26,1,-20,25,-1,
          -30,33,-7,-17,27,-9,-23,28,-4,-21,26,1,-25]
    for j,e in enumerate(exps):
        eta=(eta*C[pow(2,j-1,81)])%g
        assert (eta**2*(2-w)-2+C[pow(2,j+1,81)])%g==0
        a=P([1])
        for i in range(j+1):
            z=C[pow(2,i-1,81)]
            assert (-z*tail(z))%g==1
            a=(a*(-tail(z) if e<0 else z))%g
        U=(U*(a**abs(e)))%g
    def height(p):
        cs=[]
        for i in range(26,-1,-1):
            cs.append(abs(int(p[i])))
            p=p-p[i]*C[i]
        assert p==0
        return max(cs)
    raw=[]
    for vec in (T,b):
        x=p31.vec_to_triples(vec,27)
        y=mul(x,x,g,-1)
        tr=3*x[0]-2*x[2]
        q=(tr**2-3*y[0]+2*y[2])%g
        assert q==2*(q//2)
        B=sub(y,[(tr*a)%g for a in x])
        B[0]+=q//2
        raw+=B
    h0,h1=max(map(height,raw)), max(height((p*U**2)%g) for p in raw)
    print("B,C max height in cosine basis before and after",h0,h1)
    assert len(str(h0))==65 and h1==7100729005016319
    assert max(len(str(abs(int(x)))) for p in raw for x in p.coeffs())==69


def check_shifts():
    assert sum(BEZOUT_A)==9 and sum(BEZOUT_B)==-8
    for R in (9,27,81,243):
        m=R//3
        a,b=[next(j for j in range(m) if pow(2,j,R) in (p%R,-p%R)) for p in (13,17)]
        t=(pow(a,-1,m)*b)%m
        r=(P(BEZOUT_A)(w**8)*(-13-w**a)+P(BEZOUT_B)(w**8)*(w**b-17))%(w**m-1)
        assert (r==2) == (R<=81)
        g_bez = gcd(13**m+1,(-13)**t-17)
        if R==243:
            assert (a,b)==(8,33) and t==75 and g_bez==2
            assert r[0]==-6 and r[6]==4
        print(f"R={R} shifts ({a},{b}), t={t}, Bézout gcd",g_bez)


def signed_check():
    ctx.prec=805
    t=arb("1.324717957244746")
    for _ in range(10):
        t-=(t**3-t-1)/(3*t**2-1)
    z=acb(-t/2,(1/t-(t/2)**2).sqrt())
    d=(z+z*z-4).sqrt()
    if abs(z*z+d)<2: d=-d
    u=(z*z+d)/2
    r0=2*abs(u).log()
    kt=p23.KernelTable(target_bits=660)
    Nmax=int(kt.x_cut*float((arb(23*19*27**3)).sqrt()/(2*arb.pi()**arb("1.5")))*1.06)+20
    chi=p23.build_cubic_dirichlet_coeffs(-1,-1,0,float(t),19,6,Nmax)
    for R,m,T,b in [(1,1,None,None),(9,3,p23.T3_D23,p23.b3_D23),(27,9,p23.T9_D23,p23.b9_D23)]:
        ks=[0] if R==1 else [k for k in range(1,1+m//2) if k%3]
        dl={s*pow(2,j,R)%R:j for j in range(m) for s in (-1,1)}
        tws=[[acb(arb(2*k*dl[r])/m).exp_pi_i() if r in dl else acb(0) for r in range(R)] for k in ks]
        vals=p23.eval_Lprime_batch(chi,23,19*R**3,tws,R,kt)
        logs=[r0] if R==1 else [4*abs(x).log() for x in eval_algebraic_Vn(T,b,m,z,d)]
        if R!=1: assert abs(sum(logs)-2*r0)<arb("1e-200")
        for k,(lp,W) in zip(ks,vals):
            f=sum(logs[j]*acb(arb(2*k*j)/m).exp_pi_i() for j in range(m))
            err=abs(lp-f)
            err_up = math.nextafter(float(err.upper()), math.inf)
            w_up = math.nextafter(float(abs(abs(W)-1).upper()), math.inf)
            assert err<arb("1e-200") and abs(abs(W)-1)<arb("1e-200")
            print(f"D=-23 R={R} k={k} signed Fourier discrepancy <= {fmt_up(err_up, 4)}, ||W|-1| <= {fmt_up(w_up, 4)}",flush=True)


def check_all_layers_and_inert_towers():
    # 1. All-layers coprimality of 13^(3^n) + 1 with {3, 11, 31} and v_2 = 1
    for n in range(9):
        m = 3 ** n
        assert pow(13, m, 4) == 1
        assert pow(13, m, 3) == 1
        assert (pow(13, m, 11) + 1) % 11 != 0
        assert (pow(13, m, 31) + 1) % 31 != 0
    # 2. Explicit R=243 (m=81) split prime q_4 = 30133 and exact closed-form Bezout mod X^81-1
    q4 = 30133
    assert fmpz(q4).is_prime()
    assert q4 % 243 == 1
    roots4 = [r for r in range(q4) if (r ** 3 + r - 1) % q4 == 0]
    assert roots4 == [3949, 11458, 14726]
    assert all(pow((-2 - r) % q4, (q4 - 1) // 2, q4) == 1 for r in roots4)
    m4 = 81
    p_m4_plus_1 = 13 ** m4 + 1
    assert gcd(p_m4_plus_1, q4 - 1) == 2
    # Extended Euclidean algorithm for u*(13^81 + 1) + v*(q4 - 1) = 2
    def egcd(a, b):
        if b == 0:
            return a, 1, 0
        g, x1, y1 = egcd(b, a % b)
        return g, y1, x1 - (a // b) * y1
    g, u, v = egcd(p_m4_plus_1, q4 - 1)
    assert g == 2 and u * p_m4_plus_1 + v * (q4 - 1) == 2
    a_coeffs = [(-u) * (13 ** (m4 - 1 - k)) * ((-1) ** k) for k in range(m4)]
    rem = (P(a_coeffs) * P([-13, -1]) + P([(-v) * (1 - q4)])) % (w ** m4 - 1)
    assert rem == P([2])
    print(f"All-layers R=243 witness q_4={q4}: splits in H_4, gcd=2, closed-form Bezout mod (X^81-1) EXACT!")
    # 3. D=-23 q_19 anti-unit norm checks (j=1 norm 53 nonsquare; j=2 gives (beta^2+beta-2)^2 = T(u'^2)^2)
    f23 = P([-1, -1, 0, 1])
    delta19 = P([-4, 1, 1])
    e1 = (P([4]) + delta19 * P([0, 0, 1])) % f23
    e2 = (P([4]) + delta19 * P([0, 0, 0, 0, 1])) % f23
    assert e1 == P([5, 2, -3])
    assert e2 == P([6, -1, -2])
    assert (P([-2, 1, 1]) ** 2) % f23 == e2
    # Norm of 5 + 2*beta - 3*beta^2 in Z[beta]/(beta^3-beta-1) via resultant
    def cubic_norm_23(poly):
        c0, c1, c2 = int(poly[0]), int(poly[1]), int(poly[2])
        # Multiplication matrix of c0 + c1*x + c2*x^2 in basis 1, x, x^2 (x^3=x+1, x^4=x^2+x)
        M = [
            [c0, c2, c1],
            [c1, c0 + c2, c1 + c2],
            [c2, c1, c0 + c2],
        ]
        return (
            M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
            - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
            + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0])
        )
    assert cubic_norm_23(e1) == 53 and fmpz(53).is_prime()
    assert cubic_norm_23(e2) == 49
    # D=-23 q_43 relative discriminant norm = -43 (maximal order, h_{H_{23,43}}=1 via Minkowski < 4.81)
    delta43 = (P([2, 1, -1]) ** 2 - P([4])) % f23
    assert delta43 == P([-2, 3, -2]) and cubic_norm_23(delta43) == -43
    print("D=-23 q_19 anti-unit uniqueness (Norm=53 prime, j=2=(beta^2+beta-2)^2) and q_43 (Norm=-43) EXACT!")


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--full",action="store_true")
    args=parser.parse_args()
    check_shifts()
    check_all_layers_and_inert_towers()
    check_heights()
    check_tower(-31)
    check_tower(-23)
    if args.full:
        signed_check()
