\\ Run gp -fq -s 256M tame_pairs.gp and require the final PASS.
requirepair(ok,msg)=if(!ok,error(msg));
rootpair(m,t,z)=if(m==7,1+7*t*(1-z)^2,1-16*t^6*(1-z));
\\ Fourier basis for the kth power of the product of the two ramified primes.
pairbasis(k,m,I,Z,W,Y)={
  my(V=vector(m,i,my(t=i-1);W^t/prod(j=1,#I,Y[j]^((t*I[j]-k)\m))));
  vector(m,i,sum(j=1,m,Z^(((i-1)*(j-1))%m)*V[j])/m)
};
pairpoly(B,m,vu)={
  my(t=Mod(y,B.pol),Z=Mod(z,polcyclo(m,z)),G=[d|d<-[1..m],gcd(d,m)==1],I=[lift(Mod(d,m)^-1)|d<-G]);
  my(Y=[rootpair(m,t,Z^d)|d<-G],C=matrix(m,m),R=prod(j=1,#G,Y[j]^I[j]));
  for(s=0,m-1,for(i=0,m-1,
    C[1+(s+i)%m,1+s]=prod(j=1,#G,if((s*I[j])%m+(i*I[j])%m>=m,Y[j],1))
  ));
  my(F=charpoly(C/m,x),T=subst(subst(liftall(F),z,0),y,t),X=varhigher("X",x),W=Mod(X,X^m-R));
  requirepair(F==T&&denominator(liftall(T))==1,"integral descent");
  forstep(k=0,-(m\2),-(m\2),
    my(a=pairbasis(k,m,I,Z,W,Y),b=pairbasis(1-m-k,m,I,Z,W,Y));
    for(h=0,m-1,requirepair(sum(j=1,m,a[j]*b[(j+h-1)%m+1])==(h==0),"dual basis"));
    if(!k,requirepair(subst(T,x,a[1])==0,"radical evaluation"))
  );
  requirepair(nffactor(B,T)==Mat([T,1]),"irreducibility");
  requirepair(rnfisabelian(B,T)==1,"abelianity");
  my(A=rnfconductor(B,T,1));
  requirepair(A[1]==[vu,[0]]&&select(j->j>1,matsnf(A[3]))==[m],"cyclic conductor");
  print(["relative equation",liftall(T)])
};
certpair(B,m,q,r,s,j)={
  my(l=if(m==7,2,3),p=if(m==7,7,2),t=Mod(y,B.pol),f=if(m==7,B.pol,y^2-y-1));
  my(v=idealhnf(B,l,f),u=idealhnf(B,q,t-r),vu=idealmul(B,v,u),res=ffgen(Mod(1,l)*f));
  requirepair(isprime(q)&&q%m==1&&q%(m*p)!=1,"auxiliary prime");
  requirepair(znorder(Mod(r,q))==(q-1)/if(m==7,6,1),"theta order");
  requirepair(idealnorm(B,u)==q&&idealnorm(B,v)==m+1&&fforder(res)==m,"residue degrees");
  requirepair(rootpair(m,res,res^j)==0&&fforder(res^j)==m,"selected root over v");
  requirepair(znorder(Mod(s,q))==m&&rootpair(m,Mod(r,q),Mod(s,q))==0,"selected root over u");
  my(C=polcompositum(B.pol,polcyclo(m,y),1));
  requirepair(#C==1,"compositum");
  my(F=nfinit(C[1][1]),T=C[1][2],Z=C[1][3],a=rootpair(m,T,Z));
  requirepair(norm(a)==(m+1)*q&&poldegree(F.pol)==3*eulerphi(m),"absolute norm");
  my(D=idealfactor(F,a),P=idealprimedec(F,p));
  requirepair(Vec(D[,2])==[1,1]&&vecsort([idealnorm(F,h)|h<-Vec(D[,1])])==[m+1,q],"two primes");
  for(i=1,#P,
    requirepair(idealval(F,a-1,P[i])==if(m==7,8,17),"depth");
    requirepair(nfislocalpower(F,P[i],a,m),"local power")
  );
  my(A=bnrinit(B,vu,1),H=Mat(m),c=bnrconductor(A,H),d=bnrdisc(A,H,,3));
  print(["ray orders",bnrclassno(B,v),bnrclassno(B,u),A.no]);
  requirepair(A.cyc==[if(m==7,21,8)]&&bnrclassno(B,v)==1&&bnrclassno(B,u)==if(m==7,3,1),"ray groups");
  requirepair(c==[vu,[0]],"ordinary conductor");
  requirepair(d[1]==m&&d[3]==idealpow(B,vu,m-1),"relative discriminant");
  P=idealprimedec(B,p);
  for(i=1,#P,requirepair(bnrisprincipal(A,P[i],0)[1]%m==0,"splitting at p"));
  pairpoly(B,m,vu);
  print(["PASS pair",m,"norm",norm(a),"theta order at u",znorder(Mod(r,q))])
};
runpairs()={
  my(B=bnfinit(y^3+y-1,1));
  requirepair(abs(bnfisunit(B,Mod(y,B.pol))[1])==1,"fundamental unit");
  requirepair(bnfcertify(B)==1&&B.no==1&&B.disc==-31,"certified cubic");
  certpair(B,7,21374865688416398047,2820721991042705131,14505196509635312569,1);
  certpair(B,8,126189968047609,36710373235601,48939411996401,5);
  print("PASS tame pairs")
};
runpairs()
