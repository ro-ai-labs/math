// Integer enclosures for period-six balanced monomials and their derivatives.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <algorithm>
using I = std::int64_t;
using U = std::uint64_t;
using Z = __int128;
using W = unsigned __int128;
constexpr int N=1931, L=50, H=N+L, M=34443;
constexpr Z pow2(int k) { return Z(1)<<k; }
static Z mag(Z x) { return x < 0 ? -x : x; }
static void demand(bool ok, int line) {
    if (!ok) {
        std::fprintf(stderr, "period-six bound failed at line %d\n",line);
        std::abort();
    }
}
#define check(x) demand((x), __LINE__)
struct Pair {
    I x, y;
    Z size() const { return mag(x)+mag(y); }
};
struct Input { Z x,y; };

// Floor of a*b/2^64. Splitting off unsigned low words avoids forming a*b.
// a has magnitude <2^108, b has magnitude <2^73.
static Z mul(Z a, Z b) {
    const U u=U(a), v=U(b);
    // In C++20 signed right shift rounds toward negative infinity.
    const Z x=a>>64, y=b>>64;
    return x*y*pow2(64)+x*v+y*u+Z((W(u)*v)>>64);
}
struct Ball {
    Z x=0, y=0, e=0;
    Z size() const { return mag(x)+mag(y); }
    void times(Input a) {
        const Z r=size()+e;
        check(r < pow2(108));
        Z tx=mul(x,a.x)-mul(y,a.y);
        Z ty=mul(x,a.y)+mul(y,a.x);
        e=6+mul(e,mag(a.x)+mag(a.y))+(2*r>>64);
        x=tx;
        y=ty;
    }
    void add(Ball b,int s) {
        x+=s*b.x;
        y+=s*b.y;
        e+=b.e;
    }
};

static void pack(const Ball *row,int len,Pair *out,I *error) {
    Z mx=0;
    for(int j=0;j<len;++j) mx=std::max(mx,row[j].size());
    int bit=4;
    while(mx>pow2(bit+60)) ++bit;
    Z total=0;
    for(int j=0;j<len;++j) {
        const Ball v=row[j];
        out[j]={I(v.x/pow2(bit)), I(v.y/pow2(bit))};
        total+=2+((v.e+pow2(bit)-1)>>bit);
    }
    check(total<pow2(60));
    *error=I(total);
}

extern "C" void build(const int *pos,const int *ix,const I *words,const int *pattern,
                      Pair *p,Pair *q,Pair *diff,I *errors) {
    // The input words are ordered low, high for each coordinate.
    // Reconstruct via the signed high part, independent of host byte order.
    static_assert(sizeof(Pair)==2*sizeof(I), "pair layout");
    std::vector<Input> z(38*M);
    auto read=[](const I *s) -> Z { return Z(s[1])*pow2(64)+U(s[0]); };
    for(int i=0;i<38*M;++i)
        z[i]={read(words+4*i),read(words+4*i+2)};
    check(pos[0]==0 && pos[N]==M);
    for(int i=0;i<N;++i){
        check(pos[i+1]-pos[i]==18 || pos[i+1]-pos[i]==9);
        for(int a=pos[i];a<pos[i+1];++a){
            for(int t=0;t<19;++t){
                const int v=ix[19*a+t];
                check(t ? (pos[i]<mag(v) && mag(v)<=pos[i+1]) : v==0);
            }
        }
    }
    for(int i=0;i<38*M;++i)
        check(mag(z[i].x)<pow2(72) && mag(z[i].y)<pow2(72));
    int shifts[H][19][10];
    for(int j=0;j<H;++j)for(int b=0;b<19;++b)for(int l=0;l<10;++l) {
        int u=pattern[10*j+l];
        check(u>=0 && u<19);
        shifts[j][b][l]=(u+b)%19;
    }
    #pragma omp parallel for schedule(dynamic)
    for(int i=0;i<N;++i){
        int lo=pos[i],hi=pos[i+1];
        std::vector<Ball> P(N),Q(H),D((hi-lo)*H);
        for(int j=0;j<H;++j){
            for(int a=lo;a<hi;++a){
                for(int b=0;b<(j<N ? 19 : 2);++b){
                    const int *d=shifts[j][b];
                    Ball x{pow2(64),0,0};
                    for(int l=0;l<10;++l) x.times(z[38*a+19*(l/5)+d[l]]);
                    check(x.size()+x.e<pow2(100));
                    if(j<N) P[j].add(x,1);
                    if(b>=2) continue;
                    Q[j].add(x,b ? 1 : -1);
                    for(int l=0;l<10;++l){
                        int c=ix[19*a+d[l]];
                        if(c) D[(std::abs(c)-1-lo)*H+j].add(x,
                            (b ? 1 : -1)*(l<5 ? 1 : -1)*(c>0 ? 1 : -1));
                    }
                }
            }
        }
        pack(P.data(),N,p+i*N,errors+i);
        pack(Q.data(),H,q+i*H,errors+N+i);
        for(int a=lo;a<hi;++a)
            pack(D.data()+(a-lo)*H,H,diff+a*H,errors+2*N+a);
    }
}

// The rows of P and Q have 60 fractional bits, a trial left inverse
// has 42, and the proposed solution T has 48. A right operand is
// passed transposed for each dot product.
static Z ceildiv(Z a,int bits) { return (a+pow2(bits)-1)>>bits; }
static Z rownorm(const Pair *r,int n) {
    Z total=0;
    for(int i=0;i<n;++i) total+=r[i].size();
    return total;
}
struct Dot {
    Z x=0,y=0;
    void product(const Pair *a,const Pair *b,int n) {
        for(int i=0;i<n;++i) {
            x+=Z(a[i].x)*b[i].x-Z(a[i].y)*b[i].y;
            y+=Z(a[i].x)*b[i].y+Z(a[i].y)*b[i].x;
        }
    }
    Z size() const { return mag(x)+mag(y); }
};

extern "C" I left(const Pair *v, const Pair *at, const I *e) {
    std::vector<I> bounds(N);
    for(int j=0;j<N*N;++j) check(at[j].size()<=pow2(60));
    for(int j=0;j<N;++j) check(e[j]>=0 && e[j] <= pow2(40));
    #pragma omp parallel for schedule(static)
    for(int i=0;i<N;++i){
        const Pair *r=v+i*N;
        check(rownorm(r,N)<pow2(64));
        Z total=0;
        for(int j=0;j<N;++j){
            Dot p;
            p.product(r,at+j*N,N);
            if(i==j) p.x-=pow2(102);
            total+=p.size()+r[j].size()*e[j];
            check(total<pow2(91));
        }
        bounds[i]=I(ceildiv(total,42));
    }
    return *std::max_element(bounds.begin(),bounds.end());
}

static Z tnorm(const Pair *tt) {
    Z best=pow2(48);
    for(int i=0;i<N;++i) {
        Z sum=0;
        for(int j=0;j<L;++j){
            Z a=tt[j*N+i].size();
            check(a<pow2(56));
            sum+=a;
        }
        best=std::max(best,sum);
    }
    check(best<pow2(60));
    return best;
}

// d0 and d1 share a row. Return the l1 residual for the centers,
// scaled by 2^108. Optionally save the difference at scale 2^40.
static Z residual(const Pair *row,const Pair *tt,Pair *out) {
    Z sum=0;
    for(int j=0;j<L;++j) {
        Dot p;
        p.product(row,tt+j*N,N);
        p.x=Z(row[N+j].x)*pow2(48)-p.x;
        p.y=Z(row[N+j].y)*pow2(48)-p.y;
        if(out) {
            out[j]={I(p.x/pow2(68)),I(p.y/pow2(68))};
        } else {
            check(p.size()<pow2(108));
            sum+=p.size();
        }
    }
    return sum;
}
extern "C" I solve_bound(const Pair *v,const Pair *q,const I *e,const Pair *tt,I *err) {
    Z t=tnorm(tt);
    std::vector<I> errs(N);
    #pragma omp parallel for schedule(static)
    for(int i=0;i<N;++i){
        Z b=ceildiv(residual(q+i*H,tt,nullptr)+e[i]*t,48);
        check(b<pow2(60));
        errs[i]=I(b);
    }
    Z worst=0;
    for(int i=0;i<N;++i) {
        Z b=0;
        for(int j=0;j<N;++j) b+=v[i*N+j].size()*errs[j];
        check(b<pow2(92));
        err[i]=I(ceildiv(b,42));
        worst=std::max(worst,b);
    }
    const Z result=ceildiv(worst,42);
    check(result<pow2(50));
    for(int i=0;i<N;++i) err[i]+=I(ceildiv(result,10));
    return I(result+ceildiv(result,10));
}
extern "C" void schur(const Pair *d,const Pair *tt,Pair *out) {
    #pragma omp parallel for schedule(static)
    for(int i=0;i<M;++i) residual(d+i*H,tt,out+i*L);
}

// The rows of the local test matrix are indexed by local variables.
// Each local right inverse is stored transposed at 36 fractional bits.
extern "C" I local(const int *pos, const Pair *d, const I *e, const Pair *tt,
                   const I *err, const Pair *y, const Pair *kt) {
    // Add one to the trial norm to cover the error in T interacting
    // with the uncertainty in the derivative rows.
    Z t=tnorm(tt)+pow2(48), worst=0;
    for(int l=0;l<N;++l) {
        const int lo=pos[l], hi=pos[l+1];
        Z v=0;
        for(int j=0;j<L;++j){
            Z sum=0;
            for(int i=lo;i<hi;++i) sum+=kt[i*L+j].size();
            v=std::max(v,sum);
        }
        check(v<pow2(54));
        for(int i=lo;i<hi;++i) {
            Z epsilon=ceildiv(t*e[i],48)+2*L*pow2(20);
            Z loss=0;
            const Pair *r=d+i*H;
            for(int j=0;j<N;++j) loss+=r[j].size()*err[j];
            epsilon+=ceildiv(loss,60);
            check(epsilon<pow2(66));
            Z bound=epsilon*v;
            for(int j=lo;j<hi;++j) {
                Dot p;
                p.product(y+i*L,kt+j*L,L);
                if(i==j) p.x-=pow2(76);
                check(p.size()<pow2(76));
                bound+=p.size()*pow2(20);
            }
            worst=std::max(worst,bound);
        }
    }
    check(worst<pow2(100));
    return I(ceildiv(worst,44));
}
