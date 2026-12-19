\\ gp -fq -s 256M cubic_p_rational.gp
\\ Independent direct powers, both traces, and ray groups for K and its normal closure.
primary(B,p,m)=select(a->a>0,apply(a->valuation(a,p),bnrinit(B,p^m).cyc));
check()={
  my(f=x^3+x-1,K=bnfinit(f,1),N=bnfinit(polcompositum(f,x^2+31)[1],1));
  my(z,t,u,pp,nt=0,nr=0,one=List(),two=List(),a,b);
  if(!bnfcertify(K)||!bnfcertify(N)||K.no!=1||N.no!=1,error("class number"));
  if(abs(bnfisunit(K,Mod(x,f))[1])!=1,error("fundamental unit"));
  forprime(p=5,100000,
    z=Mod(Mod(1,p^2)*x,f);
    if(p!=31,
      t=trace(z^p); u=trace((1+z^2)^p);
      if(t==0,listput(one,p)); if(u==1,listput(two,p));
      if((t==0 && u==1)!=(z^(p^6-1)==1),error(["trace test",p]));
      if(t==0 && u==1,error(["exception",p])); nt++
    );
    if(p<=1000,
      for(m=2,3,
        a=primary(K,p,m); b=primary(N,p,m);
        if(a!=[m-1,m-1] || b!=[m-1+(p==31),m-1,m-1,m-1],error([p,m,a,b]));
        if(p==31,print(["ramified",p,m,a,b])); nr++
      )
    )
  );
  if(primary(K,31,1)!=[] || primary(N,31,1)!=[1],error("ramified level one"));
  if(Vec(one)!=[11]||#two,error("unexpected separate trace hit"));
  pp=select(P->P.e==2,idealprimedec(K,31))[1];
  if(idealval(K,Mod(x,f)^30-1,pp)!=1,error("ramified valuation"));
  for(i=1,2,
    my(p=[11,295880659][i]);
    if(!isprime(p),error("primality"));
    z=Mod(Mod(1,p^3)*x,f);
    t=lift(trace(z^p)); u=lift(trace((1+z^2)^p));
    if(t%p^2 || u%p!=1 || u%p^2==1,error("separate hit"));
    print(["single hit",p,t/p^2,((u-1)/p)%p])
  );
  print(["traces",nt,Vec(one),Vec(two),"pairs of ray checks",nr+1]);
  print("PASS cubic -31")
};
check()
