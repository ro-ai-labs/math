\\ Exact norm-compatible anti-units for K = Q(theta), theta^3+theta=1.
\\ Run gp -fq verify_cubic_norm.gp and check the final PASS.
check(ok,msg) = if(!ok,error(msg));
sigmaZ(a,j,Z) = subst(lift(a),y,Z^j);
certify() = {
  my(F=x^3+x-1,T=polcyclo(9,x),t=Mod(z,z^3+z-1),Z=Mod(y,polcyclo(9,y)));
  my(s=Z^3,w=t^2-t*s^2,U=1+t*Z,V=1+t*Z^-1,W=U/V);
  my(P=t^2*(Z+Z^5-Z^3)+(t-1)*(Z^4-Z^2)-t*Z^6);
  my(nU=prod(j=0,2,sigmaZ(U,1+3*j,Z)),nV=prod(j=0,2,sigmaZ(V,1+3*j,Z)));
  check(polisirreducible(F) && poldisc(F)==-31 && polisirreducible(T),"ground polynomials");
  check(#polcompositum(F,T)==1,"linear disjointness");
  check(Z^9==1 && s^2+s+1==0,"compatible roots");
  check(nU==1+t^3*s && nV==1+t^3*s^2 && nU==w*nV,"relative numerator and denominator");
  check(norm(U)==1-t+t^2 && norm(V)==norm(U) && norm(norm(U))==3,"absolute norms");
  check(W==P && denominator(liftall(P))==1,"integral expression");
  check(sigmaZ(w,8,Z)*w==1 && sigmaZ(W,8,Z)*W==1,"anti-unit identities");
  check(prod(j=0,2,sigmaZ(W,1+3*j,Z))==w,"norm compatibility");
};
certify()

\\ Calculate a transfer exponent in (Z/9) at a degree-one prime (q,theta-t).
transfer9(q,t,j) = {
  my(F=factormod(polcyclo(9,x),q)[,1],e=0,y,a,b,k);
  check(#F*znorder(Mod(q,9))==6,"cyclotomic splitting");
  for(i=1,#F,
    y=Mod(x,F[i]);
    a=if(j==1,(1+t*y)/(1+t*y^(-1)),y);
    b=a^((q^poldegree(F[i])-1)/9);
    k=0;
    while(k<9 && b!=y^k,k++);
    check(k<9,"ninth power residue");
    e+=k
  );
  e%9
};
checklevel() = {
  my(K=bnfinit(x^3+x-1,1),R=bnrinit(K,[27,[1]],1),O=bnrinit(K,27,1));
  my(q=[13,37,43,11],t=[6,12,5,9],A=[3,2;4,6;2,1;8,1],p,logs,s,chi);
  my(old=[0,2;1,0;2,1;2,1],B=bnfinit(polcompositum(x^3+x-1,polcyclo(3,x))[1],1));
  check(K.disc==-31 && bnfcertify(K)==1 && K.no==1,"base field");
  check(B.disc==-25947 && bnfcertify(B)==1 && B.no==1,"first cyclotomic level");
  check(R.cyc==[18,9] && O.cyc==[9,9],"level 27");
  p=vector(4,i,idealhnf(K,q[i],x-t[i]));
  logs=matconcat(vector(4,i,bnrisprincipal(O,p[i],0)));
  for(i=1,4,
    check(isprime(q[i]) && (t[i]^3+t[i]-1)%q[i]==0 && idealnorm(K,p[i])==q[i],"prime");
    for(j=1,2,
      check(transfer9(q[i],t[i],j)==A[i,j],"transfer");
      check(A[i,j]%3==old[i,j],"reduction to level nine")
    );
    print("q=",q[i]," theta=",t[i]," exponents=",A[i,]," ray log=",logs[,i])
  );
  check(matdet(logs[,1..2])%3 && matdet(A[1..2,])%3,"two bases");
  chi=vector(2);
  for(j=1,2,
    s=bnrchar(O,logs[,1..2],A[1..2,j]~/9);
    check(#s==1 && charorder(O.cyc,s[1])==9,"ordinary character");
    chi[j]=s[1];
    for(i=1,4,check(chareval(O,chi[j],p[i])==A[i,j]/9,"four Frobenii"));
    check(bnrconductor(O,chi[j])==[idealhnf(K,27),[0]],"both conductors")
  );
  for(a=1,8,
    check(bnrinit(K,[3^a,[1]]).cyc==if(a==1,[2],[2*3^(a-1),3^(a-1)]),"signed tower")
  );
  print("PASS exact norm, level 27, both order-nine transfers and signed levels through 3^8")
};
checklevel()
