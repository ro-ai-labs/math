\\ Paper 14. Degree 18, conductor 9. Use gp -fq -s 512M verify_relative_index.gp
\\ Computes the index in the full unit lattice modulo roots of unity.
check(c, msg) = if(!c,error(msg));
evaltable(P,z) = sum(i=0,2,sum(j=0,2,P[3*i+j+1]*z^i*t^j));
{
f = -((-2-x^2)^3+(-2-x^2)-1);
g = x^3-3*x+1;
v = polcompositum(f,g,1)[1];
d = v[2]; w = v[3]; t = -2-d^2;
check(t^3+t==1 && w^3-3*w+1==0 && poldegree(v[1])==18,"field");
b = bnfinit(v[1],1);
check(b.no==1 && b.tu[1]==2,"class number or roots of unity");
T = [20,-13,-22,-1,0,3,-7,5,7];
B = [4,-19,17,0,2,-3,-2,7,-6];
C = matrix(8,3);
for(k=1,3,
  s = evaltable(T,w);
  r = evaltable(B,w);
  check(s^2-d^2*r^2==4,"Pell identity");
  y = (s+d*r)/2;
  coeff = bnfisunit(b,y);
  check(#coeff==9,"not a unit");
  verify = b.tu[2]^coeff[9]*prod(i=1,8,b.fu[i]^coeff[i]);
  check(verify==y,"exact unit reconstruction");
  for(i=1,8,C[i,k]=coeff[i]);
  w = w^2-2
);
check(w==v[3],"cyclic order");
check(matsnf(C)==[0,0,0,0,0,2,1,1],"Smith factors");
print("Unit coordinates give Smith factors 1,1,2. Starting certification.");
check(bnfcertify(b)==1,"unconditional class and unit group certificate");
print("PASS. Class number 1. Indices 2 and 16 for the candidates at conductor 9.");
}
