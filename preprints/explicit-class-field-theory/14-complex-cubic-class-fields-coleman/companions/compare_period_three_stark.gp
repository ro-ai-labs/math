\\ Optional comparison with the partial zeta derivatives. No interval claims.
\\ From this directory use gp -fq -s 256M compare_period_three_stark.gp.
default(realprecision, 85);
K = bnfinit(y^3-y-1, 1);
q = idealhnf(K, 19, y-6);
r = idealhnf(K, 109, y-26);
B = bnrinit(K, [idealmul(K,q,r),[1]], 1);
Br = bnrinit(K, [r,[1]], 1);
a = lift(chinese(Mod(1,19), Mod(6,109)));
if (B.cyc != [36,2] || Br.cyc != [4], error("ray groups"));

\\ Fourier inversion of imprimitive Hecke L-series in PARI's own basis.
partials(ray, ideals) = {
  my(values = bnrL1(ray,,6), orders = ray.cyc, n = #ideals);
  my(labels = vector(n,j,bnrisprincipal(ray,ideals[j],0)));
  if (#Set(labels)!=n || #values!=n, error("missing classes"));
  my(pair(v,w) = sum(i=1,#orders,v[i]*w[i]/orders[i]));
  vector(n,j,sum(i=1,n,if(values[i][2][1]==1,
     values[i][2][2]*exp(-2*Pi*I*pair(values[i][1], labels[j])),0))/n);
}

b = select(z -> imag(z)<0, polroots(y^3-y-1))[1];
delta = sqrt(b^2+b-4);
t = b-b^2;
quartic = polroots(x^4-t*x^3+(2+t)*x^2-t*x+1);
w = select(z -> real(z)>0 && imag(z)<0, quartic)[1];
z0 = select(z -> real(z)<0 && imag(z)<0, quartic)[1];
u = sqrt(w/z0);
v = z0*u;
pure = [u,v,1/u,1/v];
purelogs = vector(4,j,-2*log(abs(pure[j])));
pureideals = vector(4,j, lift(Mod(65,109)^(j-1)));
err1 = sqrt(norml2(partials(Br,pureideals)-purelogs));

\\ The identity value is (v*Z_24)^(-2). Start from the isolated trace
\\ 1.341565... - 1.915437... i, then use the exact Artin permutation.
data = readvec("period_three_field.json")[1];
poly(co) = sum(i=1,#co, (co[i]*[1,b,b^2]~)*x^(i-1));
P = poly(data[1]);
A = poly(data[2]);
C = poly(data[3]);
D = deriv(P);
traces = polroots(P);
pick(z) = {
  my(sel = select(y -> abs(z-y)<0.0001, traces));
  if (#sel!=1, error("ambiguous root"));
  sel[1];
}
s = pick(1.341565-1.915437*I);
\\ Determine the restriction of the mixed generator to M.
exponents = select(h -> (Mod(6,109)/65^h)^27 == 1, [0,1,2,3]);
if (#exponents!=1, error("pure generator"));
step = exponents[1];
logs = vector(36);
{
  for (j=1,36,
    my(Z = (s+subst(C,x,s)/(delta*subst(D,x,s)))/2);
    logs[j] = 2*log(abs(pure[1+(1+step*(j-1))%4]*Z));
    s = pick(subst(A,x,s)/subst(D,x,s))
  );
}
mixedideals = vector(72,j, lift((-1)^((j-1)\36)*Mod(a,2071)^((j-1)%36)));
err2 = sqrt(norml2(partials(B,mixedideals)-concat(logs,-logs)));
if (max(err1,err2)>1.e-50, error("partial zeta check failed"), print("Discrepancies for all 4 and 72 classes (Euclidean norm) ", err1, " ", err2));
