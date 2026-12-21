"""Audit translation-invariant CCZ patterns of maximum degree three on three identical CSS blocks.
Python 3.10+, standard library. Coordinates xyz are decimal triples, e.g. 12 = yz^2.
"""
from itertools import product, combinations
from collections import Counter, defaultdict


def require(test, message):
    """Keep the finite checks active even under python -O."""
    if not test:
        raise ArithmeticError(message)


def reduce_row(x, basis):
    for p in sorted(basis,reverse=True):
        if (x >> p)&1:
            x ^= basis[p]
    return x

def rowspace(rows):
    basis={}
    for x in rows:
        x=reduce_row(x,basis)
        if x: basis[x.bit_length()-1]=x
    return basis

def kernel(rows,n):
    b=rowspace(rows)
    for i in range(n):
        if i not in b:
            x=1<<i
            for j in sorted(b):
                if (b[j]&x).bit_count()%2: x|=1<<j
            yield x

def run(dims,terms,expected):
    G=list(product(*map(range,dims)))
    index={x:i for i,x in enumerate(G)}
    m=len(G)
    n=3*m
    R=range(m)
    add=[[index[tuple((x+y)%d for x,y,d in zip(a,b,dims))] for b in G] for a in G]
    neg=[a.index(0) for a in add]
    sub=[[a[z] for z in neg] for a in add]
    P=[[index[tuple(map(int,str(t).zfill(3)))] for t in s] for s in terms]
    dirs=range(3)
    HX=[sum(1<<(i*m+sub[g][x]) for i in dirs for x in P[i]) for g in R]
    HZ=[sum(1<<(i*m+add[g][x]) for i,j in [(u,v),(v,u)] for x in P[j]) for g in R for u,v in combinations(dirs,2)]
    require(all((a&b).bit_count()%2==0 for a in HX for b in HZ),
            ("CSS commutation", n))
    N=list(kernel(HZ,n))
    X=list(rowspace(HX).values())
    B=rowspace(X)
    L=[]
    for f in N:
        y=reduce_row(f,B)
        if y:
            B[y.bit_length()-1]=y
            L.append(f)
    h=[sum(1<<add[g][x] for x in P[i]) for i in dirs for g in R]
    pure=0 not in h and len(set(h))==n and not any((a^b in h) for a,b in combinations(h,2))
    require(pure and len(L)==(3 if n==81 else 6),
            ("column dependencies or logical dimension", n, pure, len(L)))
    require(len(N)==len(X)+len(L) and len(rowspace(N))==len(N),
            ("kernel dimension or independence", n))
    print("n k rankX rankZ noZ123", n,len(L),len(X),n-len(N),pure)
    # Evaluation columns for N=ker HZ, and for logical X representatives.
    def columns(rows):
        return [sum(((r>>q)&1)<<i for i,r in enumerate(rows)) for q in range(n)]
    V=columns(N)
    W=columns(L)
    def xor(seq):
        r=0
        for u in seq: r^=u
        return r
    def sig(i,j,u):
        return xor(V[j*m+sub[u][x]] for x in P[i])
    signatures={(i,j,u):(sig(i,j,u),sig(j,i,neg[u])) for i,j,u in product(dirs,dirs,R)}
    eq=defaultdict(list)
    for q,s in signatures.items():eq[s].append(q)
    # For these six inputs a one-orbit incidence is impossible.
    print("class sizes",Counter(map(len,eq.values())))
    # Each type c in a given block sees a multiset of pairs of types in the other two.
    # Its list of signatures must XOR to zero, using a constant word on c.
    require((0,0) not in eq, ("zero orbit signature", n))
    require(all(len(s)%2==0 for s in P), ("odd sector weight", n))
    pairs=[(1,2),(0,2),(0,1)]
    label=lambda p,q:3*p+q
    labels={sig:{label(i,j) for i,j,u in values} for sig,values in eq.items()}
    pts={()}
    for l in labels.values():
        pts.update(tuple(sorted(p)) for p in product(l,repeat=2))
    for a,b in combinations(eq,2):
        c=a[0]^b[0],a[1]^b[1]
        if c in eq:
            pts.update(tuple(sorted(p)) for p in product(labels[a],labels[b],labels[c]))
    def shapes():
        for rows in product(pts,repeat=3):
            ts=tuple((i,l//3,l%3) for i,row in enumerate(rows) for l in row)
            if not ts:continue
            if all(tuple(sorted(label(t[a],t[b]) for t in ts if t[c]==x)) in pts for c,(a,b) in enumerate(pairs[1:],1) for x in dirs):
                yield ts
    sh=list(shapes())
    print('shapes',len(sh),Counter(map(len,sh)))
    # Repeated triples on vertices of degree two force equality of shifts
    # if two of their paired signatures are injective in the shift.
    def dup(ts):
        for t in set(ts):
            if ts.count(t)<2:continue
            if sum(sum(s[c]==t[c] for s in ts)==2 and len({signatures[t[a],t[b],d] for d in R})==m for c,(a,b) in enumerate(pairs))>=2:return True
        return False
    sh=[ts for ts in sh if not dup(ts)]
    print('after dedup',len(sh),Counter(map(len,sh)))
    def shift(uv,c):
        u,v=uv
        return (sub[v][u],v,u)[c]

    def assignments(ts):
        # Translation of blocks 2 and 3 normalizes the first orbit to (0,0).
        cur={0:(0,0)}
        linked={(l,c):[r for r,z in enumerate(ts) if r!=l and z[c]==t[c]]
                for l,t in enumerate(ts) for c in dirs}
        def choices(l,c):
            a,b=pairs[c]
            i,j=ts[l][a],ts[l][b]
            z=[r for r in linked[l,c] if r not in cur]
            if len(z)==len(linked[l,c]):return R
            x=y=0
            for r in linked[l,c]:
                if r in cur:
                    p,q=signatures[ts[r][a],ts[r][b],shift(cur[r],c)]
                    x^=p
                    y^=q
            if not z:
                return [u for g,h,u in eq.get((x,y),()) if g==i and h==j]
            r,=z
            need=label(ts[r][a],ts[r][b])
            return [d for d in R for p,q in [signatures[i,j,d]] if need in labels.get((x^p,y^q),())]
        def visit():
            if len(cur)==len(ts):
                yield tuple(cur[j] for j in range(len(ts)))
                return
            l=max((l for l in range(len(ts)) if l not in cur),
                  key=lambda l:sum(10*all(r in cur for r in linked[l,c])+any(r in cur for r in linked[l,c]) for c in dirs))
            targets=[choices(l,c) for c in dirs]
            if not all(targets):return
            d,v,u=targets
            worst=max(dirs,key=lambda c:len(targets[c]))
            if worst==0:options=product(u,v)
            elif worst==1:options=((x,add[x][delta]) for x,delta in product(u,d))
            else:options=((sub[y][delta],y) for y,delta in product(v,d))
            for uv in options:
                if shift(uv,worst) not in targets[worst]:continue
                if any(ts[l]==ts[r] and uv==w for r,w in cur.items()):continue
                cur[l]=uv
                yield from visit()
                del cur[l]
        yield from visit()
    # Full test: contraction by one X check and any two vectors of ker HZ.
    # By translation symmetry one X check suffices in each argument.
    def outer(a,b,step):
        v=0
        while a:
            bit=a&-a
            v ^= b<<((bit.bit_length()-1)*step)
            a^=bit
        return v
    def orbit(t,uv,c):
        a,b=pairs[c]
        offsets=(0,*uv)
        h=sub[offsets[a]][offsets[c]]
        k=sub[offsets[b]][offsets[c]]
        return xor(outer(V[t[a]*m+sub[h][x]],V[t[b]*m+sub[k][x]],len(N)) for x in P[t[c]])
    def logical(t,uv):
        i,j,k=t
        u,v=uv
        return xor(outer(W[i*m+g],outer(W[j*m+add[g][u]],W[k*m+add[g][v]],len(L)),len(L)**2) for g in R)
    # Independent physical gate test. Expand orbit hits on the zero check
    # directly from HX, with no projected products or bit-packed tensor.
    # After contracting by one check and one X-normalizer, the third
    # vector must belong to row(HZ). Use coset remainders for that test.
    zspan=rowspace(HZ)
    rem=[reduce_row(1<<j,zspan) for j in range(n)]
    other=X+L
    require(len(rowspace(other))==len(N), ("second basis rank", n))
    require(all((a&b).bit_count()%2==0 for a in other for b in HZ),
            ("second basis outside kernel", n))
    stars=[[g for g in R if (HX[0]>>(i*m+g))&1] for i in dirs]
    def direct(ts,us):
        for c in dirs:
            a,b=(c+1)%3,(c+2)%3
            hits=[]
            for t,(u,v) in zip(ts,us):
                for h in stars[t[c]]:
                    g=sub[h][(0,u,v)[c]]
                    q=(t[0]*m+g,t[1]*m+add[g][u],t[2]*m+add[g][v])
                    hits.append((q[a],rem[q[b]]))
            for f in other:
                if xor(w for q,w in hits if (f>>q)&1):return False
        return True
    stats=[0,0,0]
    for ts in sh:
        count=valid=nonzero=0
        for us in assignments(ts):
            count+=1
            ok=not any(xor(orbit(t,uv,c) for t,uv in zip(ts,us)) for c in dirs)
            require(direct(ts,us)==ok, ("descent tests disagree", n, ts, us))
            if not ok:continue
            valid+=1
            tensor=xor(logical(t,uv) for t,uv in zip(ts,us))
            if tensor:
                nonzero+=1
                if nonzero==1: print("Witness",us,"tensor",hex(tensor))
        if count:print("types",ts,"filtered / valid / nonzero",count,valid,nonzero)
        stats=[x+y for x,y in zip(stats,(count,valid,nonzero))]
    require(stats==expected, ("orbit totals", n, stats, expected))
    print("Totals",stats)

if __name__ == "__main__":
    # Menon et al. arXiv:2508.10714v2 Table 2, first five rows.
    # The 81-qubit positive control comes from arXiv:2610.10731 Table II.
    run((2,2,4),[[10,1,101,112],[12,13],[10,111]],[319,0,0])
    run((3,3,4),[[100,2,11,213],[21,213],[200,212]],[1298,0,0])
    run((3,9,1),[[0,10],[100,20],[200,20]],[729,8,8])
    run((2,2,7),[[10,1,101,112],[3,104],[10,14]],[784,0,0])
    run((4,4,5),[[123,134,221,232],[30,212],[104,331]],[6400,0,0])
    run((4,5,8),[[207,320,44,133],[6,222],[200,341]],[25600,0,0])
