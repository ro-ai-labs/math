// Period-six Galois permutation rank tests. Uses the same 64-bit enclosures.
#include "matrix6.cpp"

namespace {
constexpr int SR=1896, R=41, T=N+SR, Wd=T-R;
constexpr int LQ=123, LS=82;
static int chi(int u){
    if (!u) return 0;
    for(int j=1;j<=9;++j) if ((j*j)%19==u) return 1;
    return -1;
}
}
extern "C" void perm_eval(const int *pos,const int *ix,const I *words,const int *pat,
               const int *charged,Pair *v,I *err, Pair *d,Pair *rows,I *rerr){
    std::vector<Input> z(38*M);
    auto read=[](const I *s) -> Z { return Z(s[1])*pow2(64)+U(s[0]); };
    for(int i=0;i<38*M;++i) {
        z[i]={read(words+4*i),read(words+4*i+2)};
        check(mag(z[i].x)<pow2(72)&&mag(z[i].y)<pow2(72));
    }
    std::vector<int> sign(M),si(N,-1);
    int h=0;
    check(pos[0]==0&&pos[N]==M);
    for(int i=0;i<N;++i){
        int lo=pos[i],hi=pos[i+1];
        check(hi-lo==9||hi-lo==18);
        if(hi-lo==9)continue;
        si[i]=h++;
        for(int t=1;t<=18;++t) {
            int k=int(mag(ix[19*lo+t]))-1;
            check(lo<=k&&k<hi&&!sign[k]);
            sign[k]=chi(t);
        }
    }
    check(h==SR);
    int shifts[Wd][19][8];
    int weight[19];
    for(int b=0;b<19;++b)weight[b]=chi((18+b)%19);
    for(int j=0;j<Wd;++j)for(int b=0;b<19;++b)for(int l=0;l<8;++l){
        int t=pat[8*j+l];
        check(t>=0&&t<=19);
        shifts[j][b][l]=(t+b)%19+19*(l/4);
    }
    #pragma omp parallel for schedule(dynamic)
    for(int i=0;i<N;++i){
        int lo=pos[i],hi=pos[i+1];
        std::vector<Ball> q(Wd),s(Wd);
        for(int j=0;j<Wd;++j) {
            Ball p;
            for(int k=lo;k<hi;++k)for(int b=0;b<19;++b) {
                Ball x{pow2(64),0,0};
                for(int l=0;l<8;++l)if (pat[8*j+l]!=19)
                    x.times(z[38*k+shifts[j][b][l]]);
                check(x.size()+x.e<pow2(100));
                p.add(x,1);
                int y=(b==1 ? 18 : -1);
                q[j].x+=x.x*y;q[j].y+=x.y*y;q[j].e+=x.e*mag(y);
                s[j].add(x,sign[k]*weight[b]);
            }
            if(j==1||j==20){
                int f=18/(hi-lo);
                check((p.size()+p.e)*f<pow2(88));
                // D_l = P_l / 2^14, stored with 50 fractional bits.
                check(f*p.e<pow2(33));
                d[N*(j==20)+i]={I(f*p.x/pow2(28)),I(f*p.y/pow2(28))};
            }
        }
        pack(q.data(),Wd,v+i*Wd,err+i);
        if(si[i]>=0)pack(s.data(),Wd,v+(N+si[i])*Wd,err+N+si[i]);
        for(int k=lo;k<hi;++k)for(int b=0;b<2;++b){
            Ball row[95];
            for(int j=0;j<95;++j){
                Ball x{pow2(64),0,0};
                for(int l=0;l<4;++l){
                    int t=charged[4*j+l];
                    check(t>=0&&t<19);
                    x.times(z[38*k+19*(l/2)+(t+b)%19]);
                }
                check(x.size()+x.e<pow2(100));
                row[j]=x;
            }
            pack(row,95,rows+(2*k+b)*95,rerr+2*k+b);
        }
    }
}

// X is the column matrix transposed (one row per q_i or s_i).
// Trial B is m x T, scaled by 2^46. Trial Y is R x T, scaled by 2^60.
// The columns passed to Dot are contiguous to avoid stride-dependent timing.
extern "C" I perm_kernel(const Pair *xt,const I *e,const Pair *b,const Pair *y) {
    for(int j=0;j<T*Wd;++j)check(xt[j].size()<=pow2(60));
    for(int j=0;j<T;++j)check(e[j]>=0&&e[j]<pow2(22));
    std::vector<I> bounds(T);
    #pragma omp parallel for schedule(static)
    for(int i=0;i<T;++i) {
        const bool inv=i<Wd;
        const Pair *row=inv ? b+i*T : y+(i-Wd)*T;
        check(rownorm(row,T)<pow2(inv ? 63 : 66));
        Z tot=0;
        for(int j=0;j<T;++j)tot+=row[j].size()*e[j];
        const Z limit=pow2(inv ? 105 : 81);
        check(tot<limit);
        for(int j=0;j<Wd;++j) {
            Dot p;
            p.product(row,xt+j*T,T);
            if(i==j) p.x-=pow2(106);
            check(p.size()<limit);
            tot+=p.size();
            check(tot<limit);
        }
        bounds[i]=I(ceildiv(tot,inv ? 45 : 21));
    }
    return *std::max_element(bounds.begin(),bounds.end());
}

// Matrices Y_1, Y_1 D_l (and their Y_2 analogues) differ by less than 2^-20 in maximum row sum
// from the rounded matrices below (each entry at scale 2^50).
extern "C" void perm_compress(const int *pos,const Pair *y,const Pair *d,Pair *a,Pair *s) {
    for(int i=0;i<2*N;++i)check(d[i].size()<pow2(50));
    for(int i=0;i<N;++i)for(int j=0;j<i;++j)
        check(mag(Z(d[i].x)-d[j].x)+mag(Z(d[i].y)-d[j].y)>pow2(8));
    auto fill=[](const Pair *r,const Pair *d, Pair *z,int h,int w,int x,int j){
        for(int l=0;l<h;++l)for(int k=0;k<R;++k){
            const Pair &v=r[k*T+x];
            Dot p;
            if(l==0){
                p.x=Z(v.x)*pow2(50);
                p.y=Z(v.y)*pow2(50);
            }
            else p.product(&v,d+(l-1)*N,1);
            check(p.size()<pow2(111));
            z[(l*R+k)*w+j]={I(p.x/pow2(60)),I(p.y/pow2(60))};
        }
    };
    int j=0;
    for(int i=0;i<N;++i) {
        fill(y,d+i,a,3,N,i,i);
        if(pos[i+1]-pos[i]==18) {
            check(j<SR);
            fill(y,d+i,s,2,SR,N+j,j);
            ++j;
        }
    }
    check(j==SR);
}

// Rows of a are scaled by 2^50 for the two compression tests,
// or by 2^60 for the local charged blocks. The right inverse is
// passed transposed and scaled by 2^43.
static void right_proof(const Pair *a,const Pair *rt,int rows,int cols,int bits) {
    for(int i=0;i<rows*cols;++i)check(a[i].size()<=pow2(bits+1));
    for(int j=0;j<cols;++j){
        Z v=0;
        for(int i=0;i<rows;++i)v+=rt[i*cols+j].size();
        check(v<pow2(54));
    }
    for(int i=0;i<rows;++i) {
        Z sum=0;
        for(int j=0;j<rows;++j){
            Dot p;
            p.product(a+i*cols,rt+j*cols,cols);
            if(i==j)p.x-=pow2(bits+43);
            check(p.size()<pow2(bits+42));
            sum+=p.size();
        }
        check(sum<pow2(bits+42));
    }
}
extern "C" void perm_checks(const int *pos,const Pair *a,const Pair *s,
                            const Pair *rows,const I *rerr, const Pair *ia,
                            const Pair *is,const Pair *ir) {
    right_proof(a,ia,LQ,N,50);
    right_proof(s,is,LS,SR,50);
    for(int i=0;i<2*M;++i)check(rerr[i]>=0&&rerr[i]<pow2(40));
    #pragma omp parallel for schedule(static)
    for(int i=0;i<N;++i){
        int lo=2*pos[i],hi=2*pos[i+1];
        right_proof(rows+lo*95,ir+lo*95,hi-lo,95,60);
    }
}
