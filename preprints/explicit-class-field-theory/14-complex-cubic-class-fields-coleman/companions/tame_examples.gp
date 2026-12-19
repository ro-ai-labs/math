\\ PARI/GP 2.13+. Run gp -fq -s 384M tame_examples.gp and check the PASS line.
\\ x is the relative variable, y is theta and w is the cyclotomic variable.
check(ok,why) = if(!ok,error(why));
weighted(m,f,q,scale=1)={
  my(t=Mod(y,y^3+y-1),z=Mod(w,polcyclo(m,w)));
  my(D=select(i->gcd(i,m)==1,[1..m-1]), r=#D);
  my(P=vector(r,i,subst(subst(f,y,t),w,z^D[i])), I=vector(r,i,lift(1/Mod(D[i],m))));
  check(prod(i=1,r,P[i])==q,["relative norm",m]);
  \\ Multiplication by sum_h Z_h in the basis Z_0,...,Z_{m-1}.
  my(M=matrix(m,m),u);
  for(s=0,m-1, for(i=1,r, u=D[i];
    M[1+(s+u)%m,1+s]=prod(j=1,r,if((s*I[j])%m+(u*I[j])%m>=m,P[j],1))
  ));
  my(C=charpoly(M/scale,x),T=subst(subst(liftall(C),w,0),y,t));
  check(T==C && denominator(liftall(T))==1,["integral descent",m]);
  \\ Independent evaluation in L[Y]/(Y^m-A), using the single weighted radical.
  my(A=prod(i=1,r,P[i]^I[i]),g=varhigher("Y",x),Z=Mod(g,g^m-A));
  my(a=sum(i=1,r,Z^D[i]/prod(j=1,r,P[j]^((D[i]*I[j])\m)))/scale);
  check(subst(T,x,a)==0,["radical evaluation",m]);
  T
};
verifyfield(B,T,p,q,top=0)={
  my(d=poldegree(T),n=valuation(d,p),f=idealhnf(B,p*d*q),C,G,H);
  check(d==p^n && n>0 && nffactor(B,T)==Mat([T,1]),["irreducibility",d]);
  check(rnfisabelian(B,T),["abelian",d]);
  C=rnfconductor(B,T,1);
  check(C[1][1]==f && C[1][2]==[0],["finite and real conductor",d,C[1]]);
  check(select(e->e>1,matsnf(C[3]))==[d],["cyclic Artin quotient",d]);
  H=idealhnf(B,1);
  for(j=1,n,H=idealmul(B,H,idealpow(B,p^(j+1)*q,eulerphi(p^j))));
  check(rnfdisc(B,T)[1]==H,["relative discriminant",d]);
  G=bnrinit(B,f);
  check(valuation(G.no,p)-valuation(bnrinit(B,p*d).no,p)==n,["mixed index",d]);
  print(["degree",d,"conductor at p",p*d,"tame norm",norm(q),"ray",G.cyc]);
  if(top,print(liftall(T)));
};
down2(f)={
  my(g=f*subst(f,w,-w));
  sum(i=0,poldegree(g,w)\2,polcoef(g,2*i,w)*w^i)
};
run()={
  my(B=bnfinit(y^3+y-1,1),t=Mod(y,B.pol),f,q,T,H);
  check(B.disc==-31 && B.no==1 && bnfcertify(B)==1,"cubic field");
  check(polisirreducible(Mod(B.pol,19)),"19 inert");
  q=t^2-3*t+3;
  check(norm(q)==37 && idealhnf(B,q)==idealhnf(B,37,t-12),"degree one prime");
  check(znorder(Mod(12,37))==9,"order at 37");
  T=weighted(9,y-w,q);
  H=weighted(3,y^3-w,q);
  check(H==x^3-3*q*x-q*(3-2*t) && poldisc(H)==81*q^2,"cubic subfield");
  verifyfield(B,H,3,q); verifyfield(B,T,3,q,1);
  q=7*t^2-5*t+4;
  check(norm(q)==23^2 && idealhnf(B,q)==idealhnf(B,23,t^2-4*t+17),"degree two prime");
  check(polisirreducible(Mod(1,23)*(y^2-4*y+17)),"residue degree");
  check(fforder(ffgen(Mod(1,23)*(y^2-4*y+17)))==528,"order at 23");
  check(valuation(lift(q-q^8-2*t),2)>=2,"dyadic translate");
  f=1+y*w+y^2*w^2+w^3;
  forstep(j=4,1,-1,
    T=weighted(2^j,f,q,if(j==4,2,1));
    if(j==1,check(T==x^2-q,"quadratic subfield"));
    verifyfield(B,T,2,q,j==4);
    if(j>2,f=down2(f),if(j==2,f=liftall(subst(subst(down2(f),w,-1),y,t))))
  );
  \\ First instances of the norm congruences in the product construction.
  my(v=1+t^2,a,u);
  check(trace(v)==1,"trace-one element");
  forprime(p=3,47,for(n=1,3,
    u=Mod(1,p^(n+1))*(-1+p*v); a=u^(p^(n-1));
    check(norm(liftint(sum(h=0,p-1,a^h)))==Mod(1-p^n*((p-1)/2),p^(n+1)),["odd norm",p,n])
  ));
  for(n=1,12,
    u=if(n%3==2,t^3,t);
    check(valuation(norm(1+u^(2^(n-1)))-1,2)==n,["even norm",n])
  );
  print("PASS: weighted radicals, cyclic subfields, conductors, discriminants and mixed indices")
};
run()
