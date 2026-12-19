\\ PARI/GP 2.13 or later. Run with gp -fq -s 384M verify_cubic_characters.gp
\\ Check for the final PASS line. GP can recover from a top-level error.
check(b,msg) = if(!b,error(msg));
certified(f,h) = {
  my(B=bnfinit(f,1));
  check(B.no==h && bnfcertify(B)==1, ["class group", f, h]);
  B
};
verify(f,d,u,res,a,action) = {
  my(B=certified(f,1),cp=polsubcyclo(5,2),c=polcyclo(5));
  my(v=Mod(u,f),r=lift(v^24-1),q,E,L,z,y,sigma,G,J,e,ray,want);
  check(B.disc==d && d<0 && isfundamental(d), ["fundamental discriminant",f]);
  check(kronecker(d,5)==-1 && poldisc(f)%5 && #polrootsmod(f,5)==1, ["type 1+2",f]);
  check(polisirreducible(Mod(f,157)), ["auxiliary prime",f]);
  check(abs(bnfisunit(B,v)[1])==1, ["fundamental unit",f]);
  check(valuation(r,5)==a+1 && Mod(r/5^(a+1)-res,5)==0, ["unit depth",f]);
  for(n=1,3,
    ray=bnrinit(B,5^(n+1)).cyc;
    want=if(a==0,[2*5^n,5^n],[2*5^n,5^n,5^min(n,a)]);
    check(ray==want,["ray group",d,n,ray])
  );
  E=certified(polcompositum(f,cp)[1],1);
  q=polcompositum(f,c,1)[1];
  L=certified(q[1],5);
  check(L.cyc==[5] && poldegree(q[1])==12, ["cyclotomic compositum",d]);
  y=q[2]; z=q[3];
  check(q[4]*y+z==Mod(x,q[1]), ["generators",d]);
  sigma=lift(q[4]*y+z^2);
  check(Mod(subst(lift(y),x,sigma),q[1])==y && Mod(subst(lift(z),x,sigma),q[1])==z^2, ["automorphism",d]);
  G=L.gen[1];
  J=nfgaloisapply(L,sigma,G);
  e=bnfisprincipal(L,J,0)[1]%5;
  check(e==action,["class group action",d,e]);
  print([d,"h(K), h(E), h(L)",[B.no,E.no,L.no],"action",e,"v5(unit^24-1)",a+1,"ray mod 625",ray])
};
primary(v,p) = select(x -> x>1,apply(x -> p^valuation(x,p),v));
firstplateau(f,d,h,p,groups,want) = {
  my(B=certified(f,h),n0=if(p==2,2,1),prev=0,v,a,ss=-1,ee=-1);
  check(B.disc==d,["disc",d]);
  for(i=1,#groups,
    v=primary(bnrinit(B,[p^(n0+i),[1]]).cyc,p);
    check(v==groups[i],["signed primary",d,p,i,v]);
    a=sum(j=1,#v,min(valuation(v[j],p),i))-2*i;
    if(a==prev && ss<0,ss=i-1;ee=a);
    prev=a
  );
  check([ss,ee]==want,["first plateau",d,p,ss,ee]);
  print([d,p,"s,e",ss,ee])
};
mixed() = {
  my(f=x^3+x-1,B=certified(f,1),v,two,three,cyc,signedray,factors);
  check(abs(bnfisunit(B,Mod(x,f))[1])==1, "theta fundamental");
  check(Mod(x,f)^7==1-2*Mod(x,f)^2,"theta seventh power");
  certified(polcompositum(f,polcyclo(8))[1],1);
  for(a=0,8, for(b=0,5, for(s=0,1,
    v=2^a*3^b;
    signedray=if(s,[v,[1]],v);
    cyc=bnrinit(B,signedray).cyc;
    factors=if(a>=2,[2^(a-1),2^(a-2)],[]);
    if(a>=2 && s,factors=concat(factors,[2]));
    if(b>=1,
      if(a>=2,factors=concat(factors,[2,2^min(3,a-1)]),
         if(s,factors=[2]))
    );
    two=vecsort(select(z->z>1,factors),,4);
    three=if(b>=2,[3^(b-1),3^(b-1)],[]);
    check(primary(cyc,2)==two && primary(cyc,3)==three,["mixed primary",a,b,s,cyc]);
    check(prod(i=1,#cyc,cyc[i])==prod(i=1,#two,two[i])*prod(i=1,#three,three[i]),
          ["mixed order",a,b,s,cyc])
  )));
  print("108 ordinary and signed ray groups at discriminant -31")
};
octic() = {
  my(B=certified(t^3+t-1,1),u=Mod(t,B.pol),q=1+u^4,w=Mod(z,z^4+1));
  my(v=[1,3,5,7],pr=vector(4,j,1+u*w^v[j]));
  my(a=prod(j=1,4,pr[j]^v[j]));
  my(b=sum(i=1,4,y^v[i]*prod(j=1,4,pr[j]^(-floor(v[i]*v[j]/8)))));
  my(P=x^8-4*q*x^6+(14*u^2-8*u+4)*x^4+(8*u^2+4*u-8)*x^2+5*u^2+4*u-5);
  my(Q=sum(i=0,4,x^i*polcoef(P,2*i)));
  my(polys=[x^2-q,Q,P,x^2-1-u],norms=[4*q,8*q,16*q,4*(1+u)]);
  check(rnfconductor(B,x^2-u)[1]==[idealhnf(B,4),[0]],"theta quadratic conductor");
  check(norm(q)==9 && norm(1+u)==3 && prod(i=1,4,pr[i])==q,"primes at three");
  check(polresultant(y^8-a,2*x-b,y)==256*P,"octic resultant");
  for(i=1,4,
    my(F=polys[i],C);
    check(polisirreducible(rnfequation(B,F)) && rnfisabelian(B,F),["abelian",i]);
    C=rnfconductor(B,F);
    check(C[1]==[idealhnf(B,norms[i]),[0]],["conductor",i,C[1]]);
    check(matsnf(C[3])[1]==poldegree(F),["cyclic quotient",i])
  );
  print("Octic resultant, cyclic quotients and four exact conductors")
};
{
  octic();
  mixed();
  certified(polcyclo(5),1);
  certified(polsubcyclo(5,2),1);
  verify(x^3+x+7, -1327, x^2-3, 4*x^2+3*x+1, 0,3);
  verify(x^3-x^2-3*x-17, -2168, -7*x^2+42*x-62, 4*x^2+x+2, 1,2);
  verify(x^3-4*x+13, -4307, -10*x^2-48*x-55, x^2+4, 2,2);
  firstplateau(x^3+x-1,-31,1,2,[[4,2,2],[8,4,2],[16,8,2]],[1,1]);
  firstplateau(x^3+x+11,-3271,2,3,[[3,3,3],[9,9,3],[27,27,3]],[1,1]);
  firstplateau(x^3-2,-108,1,3,[[9,3],[27,9],[81,27]],[0,0]);
  check(primary(bnrinit(certified(x^3+5*x+5,1),5).cyc,5)==[5],"ramified ray at five");
  firstplateau(x^3+5*x+5,-1175,1,5,[[25,5],[125,25],[625,125]],[0,0]);
  print("PASS: class actions, unit depths, ray groups and torsion tests")
}
