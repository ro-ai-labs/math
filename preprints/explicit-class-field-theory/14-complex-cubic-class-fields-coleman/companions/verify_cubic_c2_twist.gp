\\ Signed conductor (theta+2) times the real place of Q(theta), theta^3+theta=1.
\\ Run with gp -fq verify_cubic_c2_twist.gp and check the final PASS.
\\ All checks use exact arithmetic. The analytic implication of the polynomial
\\ bound, including the branch of the normalized square root, is in the text.

check(ok, msg) = if(!ok, error(msg));

certify() = {
  my(F=y^3+y-1, K=bnfinit(F,1), th=Mod(y,F), P=idealhnf(K,th+2));
  my(ray=[P,[1]], t=th^(-5), u=1-t, f, E, w, v, Q, W, R, Z, b, A, J);
  check(poldisc(F)==-31 && K.disc==-31 && K.no==1 && bnfcertify(K)==1, "base");
  check(norm(th)==1 && idealnorm(K,P)==11 && znorder(Mod(-2,11))==5, "residue");
  check(bnrinit(K,ray).cyc==[2] && bnrinit(K,P).no==1, "signed ray");
  check(idealhnf(K,u)==P && u==-(2+th)/th^2 && norm(u)==-11, "square class");
  Q=x^2-(1-th)*x+(1+th^2);
  check(poldisc(Q)==u && rnfdisc(K,Q)[1]==P, "relative discriminant");
  R=rnfconductor(K,Q);
  check(R[1]==ray && abs(matdet(R[3]))==2, "initial conductor");

  \\ For the positive real root rho, |t|^2=rho^5 at either complex place.
  check(subst(F,y,0)<0 && subst(F,y,69/100)>0 && (69/100)^5<(2/5)^2, "complex bound");
  f=sum(j=0,6,binomial(2*j,j)*(x/4)^j);
  E=1-(1-x)*f^2;
  check(valuation(E,x)==7 && poldegree(E)==13 && subst(E,x,1)==1, "tail support");
  check(vecmin(Vec(E))>=0 && (2/5)^7<1/512 && 1/512<1/32, "complex tail");
  w=subst(f,x,t); v=u*w^2;
  check(w!=0 && 1-v==subst(E,x,t), "smoothed square class");
  Q=x^2-x+(1-v)/4;
  W=2^22*subst(Q,x,x/2^11);
  check(W==x^2-2^11*x+2^20*(1-v) && denominator(liftall(W))==1, "integral model");
  R=rnfconductor(K,W);
  check(R[1]==ray && abs(matdet(R[3]))==2, "trace-one conductor");
  check(rnfdisc(K,W)[1]==P && polisirreducible(rnfequation(K,W)), "trace-one field");

  \\ Exact trace-one orbit. In character coordinates 0,1 for C2, Delta
  \\ pulls back functions by addition modulo 2. B has coordinates (1,b).
  Z=Mod(x,Q); b=2*Z-1;
  check(b^2==v && ((1-th+b/w)/2)^2-(1-th)*((1-th+b/w)/2)+1+th^2==0, "change of root");
  check(Z+(1-Z)==1 && (1-Z)^2-(1-Z)+(1-v)/4==0, "conjugates");
  A=vector(2,i,Z+(-1)^(i-1)*(1-Z));
  check(A==[1,b], "character coordinates");
  J=matrix(2,2,i,j,if(i==2 && j==2,v,1));
  for(i=0,1,for(j=0,1,
    check(A[i+1]*A[j+1]==J[i+1,j+1]*A[(i+j)%2+1], ["coboundary",i,j]);
    for(k=0,1,
      check(J[i+1,j+1]*J[(i+j)%2+1,k+1]==J[j+1,k+1]*J[i+1,(j+k)%2+1], "cocycle")
    )
  ));
  print("Tail numerator over 2^20 = ",2^20*E);
  print("PASS signed ray C2, discriminant, conductor, ||J-1||_1 < 1/512, exact coboundary")
};
certify()
