\\ Run with gp -q -f -s 512M recover.gp from this directory.
default(realprecision,166);
if(type(DATA)!="t_VEC",read("periods-cache.gp"));
\\ Numerical recognition is separate from all subsequent exact tests.
check(b,msg)=if(!b,error(msg));
periods(m)={
  my(v=if(m==3,[DATA[2]],[DATA[3],DATA[4],DATA[2],DATA[5]]),z=exp(2*Pi*I/m));
  vector(m,j,(4*DATA[1]+2*real(sum(k=1,#v,v[k]*z^(k*(1-j)))))/m)
};
\\ The polynomial is Y^2 - B Y + S - 4. Search simultaneously at m real places.
decode(rs,scale)={
  my(m=#rs,h=3*m,a=polrootsreal(y^3+y-1)[1],ws,ys,base,eq,J,rel,c,d);
  ws=vector(m,j,if(m==1,0,2*cos(2*Pi*2^(j-1)/(3*m))));
  ys=vector(m,j,2*cosh(rs[j]));
  base=matrix(m,h,i,j,a^((j-1)%3)*ws[i]^((j-1)\3));
  eq=matconcat([base,-matdiagonal(ys)*base,Col(vector(m,j,ys[j]^2-4))]);
  J=matconcat([matid(2*h+1);round(10^scale*eq)]);
  rel=qflll(J)[,1];
  check(abs(rel[2*h+1])==1,"no monic relation recovered");
  rel*=rel[2*h+1];
  print("m=",m," max coefficient ",vecmax(abs(rel))," numerical residual ",norml2(eq*rel)^0.5);
  check(norml2(eq*rel)<10^(-2*(scale-10)),"weak numerical relation");
  c=rel[1..h]; d=rel[h+1..2*h];
  \\ Tr(Q)-Q=S over the cubic algebra. Tr(theta)=0 and Tr(theta^2)=-2.
  [concat(vector(m,j,[c[3*j-2]/2-c[3*j],-c[3*j-1],-c[3*j]])),Vec(d)]
};
ev(v,t,w)=sum(j=1,#v,v[j]*t^((j-1)%3)*w^((j-1)\3));
coeffs(v,m,e,w)={
  my(h=3*m,mat=matrix(h,h,i,j,polcoef(lift(e^((j-1)%3)*w^((j-1)\3)),i-1)));
  Vec(matsolve(mat,Colrev(Vec(lift(v),-h))))
};
\\ B=(Tr(T)^2-Tr(T^2))/2 - T(Tr(T)-T).
testB(tv,bv,e,w)={
  my(t=ev(tv,e,w),tr=0,tr2=0);
  for(j=0,#tv/3-1,
    my(a=tv[3*j+1],b=tv[3*j+2],c=tv[3*j+3]);
    tr+=(3*a-2*c)*w^j
  );
  for(j=0,#tv/3-1,for(k=0,#tv/3-1,
    my(v=tv[3*j+1..3*j+3],z=tv[3*k+1..3*k+3]);
    tr2+=sum(r=1,3,sum(s=1,3,v[r]*z[s]*[3,0,-2,3,2][r+s-1]))*w^(j+k)
  ));
  check(ev(bv,e,w)==(tr^2-tr2)/2-t*(tr-t),"incorrect linear coefficient")
};
\\ Choose the embedding at the complex place once, with |u| > 1.
zc=polroots(y^3+y-1)[3];
dc=sqrt(-zc-2);
if(abs(zc+zc^2+dc)<2,dc=-dc);
liftLayer(m,rs,scale)={
  my(v=decode(rs/2,scale),f=y^3-3*y,g=if(m==3,f+1,subst(f,y,f)+1));
  my(R=polcompositum(y^3+y-1,g,1)[1],E=nfinit(R[1]),e=R[2],w=R[3]);
  my(Q=ev(v[1],e,w),T=nfroots(E,x^2-Q)[1],b=nfroots(E,x^2-(Q-4)/(-e-2))[1]);
  my(tv=coeffs(T,m,e,w),bv=coeffs(b,m,e,w),res,logs);
  check(denominator(tv)==1 && denominator(bv)==1,"nonintegral coefficients");
  check(T^2==Q && T^2-(-e-2)*b^2==4,"quadratic norm failure");
  testB(tv,v[2],e,w);
  if(m==3,check(ev(decode(rs,70)[1],e,w)==(Q-2)^2,"unhalved trace disagrees"));
  logs=vector(m,j,my(wj=2*cos(2*Pi*2^(j-1)/(3*m)));4*log(abs((ev(tv,zc,wj)+dc*ev(bv,zc,wj))/2)));
  if(logs[1]*rs[1]<0,bv=-bv;logs=-logs);
  res=norml2(logs-rs)^0.5;
  print("m=",m," numerical signed-log error ",res);
  check(res<10^-80,"signed logs do not match");
  if(tv[1]<0,tv=-tv;bv=-bv);
  print("T",m," = ",tv,";");print("b",m," = ",bv,";");
  [tv,bv]
};
\\ Base field. No sextic is supplied to the recognition step.
baseCheck()={
  my(v=decode([DATA[1]],54),K=bnfinit(y^3+y-1,1),e=Mod(y,K.pol),t,H,P,u,th,idx);
  t=nfroots(K,x^2-ev(v[1],e,0))[1];
  if(subst(lift(t),y,polrootsreal(K.pol)[1])<0,t=-t);
  testB(Vecrev(Vec(lift(t),-3)),v[2],e,0);
  print("Base trace ",lift(t));
  P=polresultant(K.pol,x^2-lift(t)*x+1,y);
  print("Base polynomial ",P);
  check(t==e+e^2 && t^2-4==-e-2 && norm(t^2-4)==-11,"base target mismatch");
  check(polisirreducible(P) && poldisc(P)==-31^2*11,"unexpected sextic");
  H=bnfinit(subst(P,x,y),1); u=Mod(y,H.pol); th=2-(u+1/u)^2;
  check(bnfcertify(H) && bnfcertify(K) && H.no==1 && K.no==1,"class groups");
  check(H.tu[1]==2 && K.tu[1]==2 && abs(bnfisunit(K,e)[1])==1,"torsion or generator");
  idx=abs(matdet(matconcat([bnfisunit(H,u),bnfisunit(H,th)])[1..2,]));
  check(idx==2,"regulator index other than two");
  check(abs(DATA[1]-2*log(abs((zc+zc^2+dc)/2)))<10^-80,"base log mismatch");
  \\ Mixed rank example at 13, with c(u)=1/u.
  my(pi=2*u^3+u^2+1,pic=2/u^3+1/u^2+1);
  check(norm(pi)==169 && idealnorm(H,idealadd(H,pi,pic))==1,"13 generator");
  check(idealnorm(H,idealadd(H,pi,th-6))==1,"wrong prime at 13");
  print("Certified class numbers, regulator index and mixed-rank generator at 13")
};
unitAt(pair,e,w,d)=((ev(pair[1],e,w)+d*ev(pair[2],e,w))/2)^2;
sig(z)=z^2-2;
normTests(v3,v9)={
  my(f=y^3-3*y,R=polcompositum(y^3+y-1,subst(f,y,f)+1,1)[1],e=R[2],w=R[3]);
  my(d=Mod(x,x^2+e+2),u=(e^2+e+d)/2,w3=w^3-3*w);
  my(a3=unitAt(v3,e,w3,d),a9=unitAt(v9,e,w,d),z=w,res9=1,res3=1);
  check(a3*unitAt(v3,e,w3,-d)==1 && a9*unitAt(v9,e,w,-d)==1,"norm one");
  for(j=0,8,
    if(j%3==0,res9*=unitAt(v9,e,z,d));
    if(j<3,res3*=unitAt(v3,e,z^3-3*z,d));
    z=sig(z)
  );
  check(z==w && res9==a3 && res3==u^4,"cyclotomic norm mismatch");
  check(a3!=unitAt(v3,e,sig(w3),d) && a9!=unitAt(v9,e,sig(sig(sig(w))),d),"old layer");
  print("Exact anti-unit and norm tests passed at 9 and 27")
};
localTests(v3,v9)={
  my(ii=Mod(Mod(1,3)*y,y^2+1),eps=Mod(x,x^3));
  \\ theta=-1, d=2i and u=i in the residue field. lambda=w-2.
  for(j=1,2,
    my(pair=if(j==1,v3,v9),a=unitAt(pair,-1,2+eps,2*ii),c=unitAt(pair,-1,2+eps+eps^2,2*ii));
    check(polcoef(lift(a),0)==1,"wrong residue");
    print("mod lambda^3, A",j," = ",lift(a),", sigma(A)/A = ",lift(c/a));
    check(c/a!=1,"zero first local test");
    if(j==1,check(c/a==1+ii*eps^2,"wrong derivative at 9"))
  );
  my(lam=Mod(x,x^9),jet=unitAt(v9,-1,2+lam,-2*ii));
  check(subst(lift(jet),x,eps)==unitAt(v3,-1,2+eps,2*ii),"inconsistent jets");
  print("F mod (3,L^9) in 1,i coordinates ",vector(9,j,my(a=lift(polcoef(lift(jet),j-1)));[lift(polcoef(a,0)),lift(polcoef(a,1))]));
  check(jet*unitAt(v9,-1,2+lam,2*ii)==1,"anti-involution on jet");
  \\ Compute the Iwasawa log using 3^24 extra digits before division.
  my(M=3^24,z=Mod(2,M^2),k=Mod(2,M^2),i=Mod(y,y^2+1));
  for(j=1,7,z-=(z^3+z-1)/(3*z^2+1));
  for(j=1,7,k-=(k^2-z-2)/(2*k));
  my(u=(z^2+z+i*k)/2,r=liftall(u^(4*M)-1)/M);
  check(denominator(r)==1 && polcoef(r,0)==0,"log precision or trace");
  my(L=lift(Mod(polcoef(r,1),M)/4));
  print("log_3(u) mod 3^24 = ",L," i");
  check(L%9==6,"wrong logarithm at 3")
};
run()={
  baseCheck();
  my(v3=liftLayer(3,periods(3),55),v9=liftLayer(9,periods(9),134));
  normTests(v3,v9);
  localTests(v3,v9);
  print("PASS")
};
run()
