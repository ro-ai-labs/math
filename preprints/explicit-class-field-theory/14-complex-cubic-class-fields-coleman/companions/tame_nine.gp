\\ Run with gp -fq -s 256M tame_nine.gp. Check the final PASS.
check(b,msg)=if(!b,error(msg));
beta(t,z)=73-13*z-328*z^2-204*z^3+9*z^4-311*z^5+t*(-156*z-115*z^2-4*z^3-102*z^4+z^5)+t^2*(-70-33*z-20*z^3+28*z^4);
verify()={
  my(f=x^3+x+11,B=bnfinit(f,1),v=idealhnf(B,7,x-2),r,y,E,P,F,t,z,w,h,alpha,a);
  check(B.disc==-3271 && B.no==2 && bnfcertify(B)==1,"cubic certification");
  check(idealnorm(B,v)==7 && valuation(7-1,3)==1,"tame prime");
  r=bnrinit(B,9).cyc; y=bnrinit(B,idealmul(B,9,v)).cyc;
  check(r==[6,3,3] && y==[6,6,3],"mod-3 ray obstruction");
  E=Mod(-x-2,f);
  check(norm(E)==1 && valuation(lift(E^8-1),3)==2 && Mod((-2-2)^8,7)==Mod(2,7),"unit obstruction");
  print("ray groups at 9 and 9v: ",r," and ",y);
  P=polcompositum(f,polcyclo(9),1)[1];
  h=P[1];t=P[2];z=P[3];
  check(poldegree(h)==18 && t^3+t+11==0 && z^6+z^3+1==0,"compositum");
  F=nfinit(h);
  w=idealadd(F,idealhnf(F,7,t-2),idealhnf(F,7,z^3-2));
  check(idealnorm(F,w)==7^3 && polisirreducible(Mod(x^3-2,7)),"degree-three prime");
  alpha=beta(t,z);
  check(norm(alpha)==7^6,"norm");
  check(idealhnf(F,alpha)==idealpow(F,w,2),"principal square");
  a=Mod(Mod(x,49),x^3-30);
  check(beta(23,a)==0 && (23^3+23+11)%49==0 && (30^2+30+1)%49==0,"lift mod 49");
  check((2*(1+4+7))%9==6,"inertia");
  print("N(w) = ",idealnorm(F,w),", N(beta) = ",norm(alpha),", (beta) = w^2");
  print("PASS tame nine")
};
verify()
