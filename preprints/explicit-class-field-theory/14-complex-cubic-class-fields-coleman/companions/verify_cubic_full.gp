\\ Full signed ray level 9 for K = Q(theta), theta^3 + theta = 1.
\\ Run gp -fq verify_cubic_full.gp and check the final PASS.
\\ All tests are exact. No computations with numerical roots are needed.
check(ok,msg) = if(!ok,error(msg));
barZ(a) = subst(lift(a),y,Mod(y^2,y^2+y+1));
abs2K(a) = if(a==0,0,norm(a)/a);
red(a,q,t,h) = subst(subst(liftall(a),y,h),z,Mod(t,q));
raylog(a) = {
  my(T=lift((a^8-1)/3));
  check(denominator(T)==1,"nonintegral ray logarithm");
  vector(3,i,polcoef(T,i-1,z))~ * Mod(1,3)
};
certify() = {
  my(F=z^3+z-1,K=bnfinit(F,1),th=Mod(z,F),Z=Mod(y,y^2+y+1));
  my(R=bnrinit(K,[9,[1]],1),P=idealprimedec(K,3),T=th+2*th^2);
  my(w=th^2-th*Z^2,k=(250+46*th+146*th^2+(33+20*th+4*th^2)*Z)/81);
  my(u=[w*k^3,Z*((1-2*Z)/3)^3,-3*((1+2*th)/4)^2],p,r,S,U,V);
  my(Q=[x^3-3*x-T,x^3-3*x+1,x^2+x+1],orders=[3,3,2],D);
  my(primes=[13,37,43,11],roots=[6,12,5,9],zetas=[3,10,6]);
  my(alpha=[1+2*th,1+3*th,1+2*th+3*th^2,th+2],ideal,logs,B);
  my(tab=[0,2,0;1,0,0;2,1,0;2,1,1],q,t,h,L,j,e,rr,sym,chars,sol);
  my(ct=0,A,C,expected,combo,eps);
  check(bnfcertify(K)==1 && K.no==1 && K.disc==-31,"certified cubic base");
  check(R.cyc==[6,3] && bnrinit(K,9).cyc==[3,3] && bnrinit(K,[3,[1]]).cyc==[2],"signed and ordinary ray groups");
  check(#P==2 && P[1].f==1 && P[2].f==2 && P[1].e==1 && P[2].e==1,"primes at 3");
  check(idealhnf(K,3,th+1)==idealhnf(K,P[1]),"linear factor");
  check(w*barZ(w)==1 && w+barZ(w)==T && T^2+3*th^2==4,"cubic descent");
  check(th^8==3*th-2 && th^4==th-th^2,"unit computations");
  check(denominator(liftall(3^12*u[1]))==1 && denominator(liftall(27*u[2]))==1 && denominator(liftall(16*u[3]))==1,"allowed denominators");

  \\ Positive norms certify strict inequalities at the unique real place.
  p=polcoef(lift(u[1]-1),0,y); r=polcoef(lift(u[1]-1),1,y);
  S=(abs2K(2*p-r)+3*abs2K(r))/2;
  check(u[1]==1+p+r*Z && norm(1/640000-S)>0,"first cubic radii");
  check(u[2]==(18-Z)/27 && norm(1-u[2])==73/729 && 73/729<1/4,"second cubic radii");
  check(norm(1/4-abs2K(u[3]-1))==1096119/16777216,"quadratic radius");
  for(i=1,3,
    check(polisirreducible(rnfequation(K,Q[i])),"irreducibility");
    D=rnfconductor(K,Q[i]);
    check(D[1]==[idealhnf(K,if(i<3,9,3)),[i==3]] && abs(matdet(D[3]))==orders[i],"relative conductor or order");
    check(rnfdisc(K,Q[i])[1]==idealhnf(K,if(i<3,81,3)),"relative discriminant")
  );

  ideal=vector(4,i,idealhnf(K,alpha[i]));
  logs=matconcat(vector(4,i,bnrisprincipal(R,ideal[i],0)));
  for(i=1,4,
    q=primes[i]; t=roots[i];
    check(isprime(q) && norm(alpha[i])==q && ideal[i]==idealhnf(K,q,th-t) && subst(F,z,t)%q==0,"prime label");
    h=if(q%3==1,Mod(zetas[i],q),Mod(Mod(1,q)*y,y^2+y+1));
    check(h^2+h+1==0 && h!=1,"cubic root of unity");
    for(l=1,2,
      U=red(u[l],q,t,h); V=red(barZ(u[l]),q,t,h);
      check(U*V!=0,"unusable Kummer reduction");
      if(q%3==1,
        sym=(U*V^2)^((q-1)/3),
        check(U^q==V,"inert substitution");
        sym=U^((q^2-1)/3)
      );
      check(sym==h^tab[i,l],"cubic power residue")
    );
    e=if(q%3==1,1,-1);
    check((2*(e*q-1)/3)%3==tab[i,2],"cyclotomic exponent");
    rr=red(u[3],q,t,h);
    check((rr==0)==(q==13),"quadratic support");
    \\ At 13, remove the vanishing square before taking the residue.
    check(Mod(-3,q)^((q-1)/2)==e && e==(-1)^tab[i,3],"quadratic power residue");
    if(rr!=0,check(rr^((q-1)/2)==e,"scaled quadratic residue"));
    L=raylog(alpha[i]);
    check(-vecsum(L)==tab[i,1] && L[3]==tab[i,2],"ray logarithm");
    print("q=",q,"  theta=",t,"  (j1,j2,epsilon)=",tab[i,],"  PARI ray log=",logs[,i])
  );
  check(matdet(tab[1..2,1..2])%3!=0,"cubic rank");
  check(matdet(matconcat([raylog(th),raylog(alpha[1]),raylog(alpha[2])]))!=0,"ordinary ray generation");
  B=matconcat([logs[,4],logs[,2]]);
  check(mathnf(matconcat([matdiagonal(R.cyc),B]))==matid(2),"11 and 37 generate");
  chars=vector(3);
  for(l=1,3,
    sol=bnrchar(R,B,[tab[4,l],tab[2,l]]/orders[l]);
    check(#sol==1 && charorder(R.cyc,sol[1])==orders[l],"character order");
    chars[l]=sol[1];
    for(i=1,4,check(chareval(R,chars[l],ideal[i])==tab[i,l]/orders[l],"ray evaluation"))
  );
  for(a=0,2,for(b=0,2,for(c=0,1,
    A=a*chars[1]+b*chars[2]+c*chars[3];
    C=vector(2,i,A[i]%R.cyc[i]);
    check(charorder(R.cyc,C)==if(a+b,3,1)*if(c,2,1),"combined order");
    expected=idealmul(K,idealpow(K,P[1],if((a+b)%3,2,c)),idealpow(K,P[2],if(a+b,2,c)));
    check(bnrconductor(R,C)==[expected,[c]],"combined signed conductor");
    ct++
  )));
  check(ct==R.no,"total characters");
  combo=alpha[1]*alpha[2]^2*alpha[3]^2*alpha[4];
  check(vector(3,l,chareval(R,chars[l],combo))==[2/3,2/3,1/2],"mixed Frobenius");
  eps=alpha[1]*alpha[2]*alpha[4];
  check(vector(3,l,chareval(R,chars[l],eps))==[0,0,1/2] && bnrisprincipal(R,eps,0)==bnrisprincipal(R,8,0),"pure sign class");
  print("PASS signed level 9, 18 characters, 18 conductors, power residues and mixed Frobenius")
};
certify()
