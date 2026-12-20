\\ Optional numerical comparison, independent of the gamma series.
\\ Run with gp -fq compare_sextic_stark.gp.  No certified error bounds.
default(realprecision, 70);
K = bnfinit(y^3-y-1, 1);
q = idealhnf(K, 19, y-6);
l = idealhnf(K, 7, y-5);
B = bnrinit(K, [idealmul(K,q,l),[1]], 1);
Bq = bnrinit(K, [q,[1]], 1);

\\ Invert the Fourier transforms of the imprimitive Hecke L-derivatives.
partials(ray, n) = {
  my(values = bnrL1(ray,,6), w = exp(2*Pi*I/n));
  my(a = bnrisprincipal(ray, 2-y, 0)[1]);
  if (ray.cyc != [n] || gcd(n,a) != 1, error("Artin order"));
  vector(n, j, sum(i=1,n, if(values[i][2][1]==1,
     values[i][2][2]*w^(-a*(j-1)*values[i][1][1]), 0))/n);
}

\\ The ordering below is fixed by the log intervals of the gamma values.
b = select(z -> imag(z)<0, polroots(y^3-y-1))[1];
u = select(z -> abs(z)>1, polroots(x^2-b^2*x+1))[1];
s = b + (1-b^2)*u;
v = -(1-b^2)*u;
roots = polroots(x^3-s*x^2-u*v*x+u);
logs = vecsort(vector(3, j, log(abs(roots[j]))));
for (i=1,3, if (floor(1000*logs[i]) != [-164,-74,602][i], error("log order")));

\\ Frobenius at (2-beta) inverts and cycles the three roots.
pred = vector(6, j, 2*(-1)^(j-1)*logs[1+(j+1)%3]);
errors = [norml2(partials(B,6)-pred),norml2(partials(Bq,2)-[1,-1]*log(abs(u)))];
if (vecmax(errors)>1.e-100, error("partial zeta check failed"), print("Discrepancies in moduli 133 and 19 (Euclidean norm) ", sqrt(errors[1]), " ", sqrt(errors[2])));
