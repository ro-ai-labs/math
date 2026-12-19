\\ PARI/GP 2.13+  gp -fq -s 384M missing_nines.gp
\\ Check for the final PASS line. GP can recover from a top-level error.
check(b,msg)=if(!b,error(msg));
F11=(-z^4-z^2)*y^2+(z^3+1)*y+(z^5-z^4+z^3-z);
F97=(z^3+z^2+z-1)*y^2+(-2*z^5+z^4+z^3+1)*y+(z^5-z^4+2*z^2+z);
D11=y^2-y+3;D97=5*y^2+19;
G11=y*(z^4-z^3)+z^8;G97=-y^(-5)*z^3-y^(-4)*z^5;
H11=z^6;H97=-y^(-5)*z^3-y^(-4);
C11=[-3,1,-1;2,-8,0;2,8,0;1,-5,15;-5,4,-9;-13,18,-4;13,-12,-6;5,-4,-4;-1,-5,9];
C97=[-19,0,-5;85,-32,41;291,354,129;-1653,-1176,-592;-319,-935,-2127;1503,3604,2094;2766,309,2140;413,-800,826;2526,-3073,-1070];
log9(a,b)={check(b^9==1 && b^3!=1,"primitive ninth root");for(j=0,8,if(a==b^j,return(j))); error("symbol")};
evaluate(f,t,w)=subst(subst(f,y,t),z,w);
residues(f,t,w,N)=log9(evaluate(f,t,w)^((N-1)/9),w);
artin(f,Y,W,N,expected)={
  my(v11=ffgen(Mod(1,11)*polcyclo(9,z)),v17,vs=[7,13,14],r=vector(4));
  check(evaluate(f,Y,W)==0,"target prime");
  r[1]=residues(f,-2,v11,11^6);
  for(i=1,3,v17=ffgen(Mod(1,17)*(z^2-vs[i]*z+1));r[i+1]=residues(f,6,v17,17^2));
  check(r==expected,["residue symbols",r]);
  my(s=[log9((Y+2)^((N-1)/9),W),log9((Y^2-2)^((N-1)/9),W)]);
  check(s==[r[1],(r[2]+r[3]+r[4])%9] && log9(Y^((N-1)/9),W)==0,"wild cancellation");
  print(["Frobenius exponents",r,"tame symbols",s])
};
detpoly(f,d,g,h,q)={
  my(t=Mod(y,y^3+y-1),v=Mod(z,polcyclo(9,z)),D=[1,2,4,5,7,8],I=[1,5,7,2,4,8]);
  my(P=vector(6,i,evaluate(f,t,v^D[i])),M=matrix(9,9));
  check(prod(i=1,6,P[i])==q,"relative norm");
  my(W=vector(9,i,my(s=i-1);if(s==0,subst(d,y,t),if(s%3,evaluate(g,t,v^s),evaluate(h,t,v^(s\3))))));
  for(s=0,8,for(i=0,8,
    M[1+(s+i)%9,1+s]=W[i+1]*prod(j=1,6,if((s*I[j])%9+(i*I[j])%9>=9,P[j],1))
  ));
  my(C=charpoly(M/9,x),T=subst(subst(liftall(C),z,0),y,t));
  check(C==T && denominator(liftall(T))==1,"integral descent");
  \\ Independent single-radical check.
  my(A=prod(j=1,6,P[j]^I[j]),Y=varhigher("Y",x),Z=Mod(Y,Y^9-A));
  my(a=sum(i=0,8,W[i+1]*Z^i/prod(j=1,6,P[j]^((i*I[j])\9)))/9);
  check(subst(T,x,a)==0,"single-radical evaluation");
  T
};
verify(B,f,d,g,h,q,N,C,ray)={
  my(T=detpoly(f,d,g,h,q),t=Mod(y,B.pol),R,Q=idealhnf(B,q));
  check(idealnorm(B,Q)==N && Vec(idealfactor(B,Q)[,2])==[1],"prime ideal");
  check(Vec(T)==concat([1],Vec(C*[1,t,t^2]~)),"coefficient table");
  check(nffactor(B,T)==Mat([T,1]) && rnfisabelian(B,T),"abelian nonic");
  R=rnfconductor(B,T,1);
  check(R[1][1]==Q && R[1][2]==[0],"finite and infinite conductor");
  check(select(e->e>1,matsnf(R[3]))==[9],"cyclic quotient");
  check(bnrinit(B,Q).cyc==[ray],"full ordinary ray");
  check(rnfdisc(B,T)[1]==idealpow(B,Q,8),"relative discriminant");
  print(["tame norm",N,"ray order",ray,"discriminant norm",N^8]);
  print(liftall(T))
};
run()={
  my(B=bnfinit(y^3+y-1,1),t=Mod(y,B.pol),u=ffgen(Mod(1,97)*B.pol),v=22*u^2-32*u+47);
  check(B.no==1 && B.disc==-31 && bnfcertify(B)==1,"cubic certification");
  check(idealhnf(B,9*t^2-3*t+7)==idealhnf(B,1117,t-252),"prime over 1117");
  check(idealhnf(B,97*t^8)==idealhnf(B,97),"inert prime");
  check(znorder(Mod(252,1117))==31 && fforder(u)==3169,"orders of theta");
  check([lift(Mod(1,3)*lift((a^8-1)/3))|a<-[t,t+2,t^2-2]]==[y+2,y^2+y+2,1],"basis at three");
  artin(F11,Mod(252,1117),Mod(777,1117),1117,[2,4,4,5]);
  verify(B,F11,D11,G11,H11,9*t^2-3*t+7,1117,C11,18);
  artin(F97,u,v,97^3,[4,6,6,7]);
  verify(B,F97,D97,G97,H97,97*t^8,97^3,C97,144);
  print("PASS: both primitive ordinary nonics, radicals, conductors and discriminants")
};
run()
