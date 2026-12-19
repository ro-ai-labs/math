\\ Run with gp -fq -s 256M artin_examples.gp and require the final PASS.
need(ok,msg)=if(!ok,error(msg));
checkray(f,m,l,want)={
  my(B=bnfinit(f,1),d=poldegree(f),R=polrootsmod(f,l),A,P=1);
  need(B.no==1&&bnfcertify(B)==1,"class number");
  need(isprime(l)&&l%(2*m)==1&&#R==d&&lift(R)==want,"split prime");
  need(B.sign==[d-2,1]&&polgalois(f)[1]==d!,"signature or group");
  for(i=1,d,
    my(t=R[i],p=idealhnf(B,l,y-lift(t)));
    need(idealnorm(B,p)==l,"prime norm");
    for(j=1,#B.fu,need(subst(lift(B.fu[j]),y,t)^((l-1)/m)==1,"unit residue"));
    need(bnrclassno(B,p)%m==0,"single ray");
    P=idealmul(B,P,p);
    A=bnrinit(B,P);
    need(#[h|h<-A.cyc,h%m==0]==i,"ordinary ray m-rank")
  );
  print(["d, m, l",d,m,l,"ray type at all primes",A.cyc]);
};
runexamples()={
  my(f=y^3+y-1,g=y^4+2*y^3-5*y^2+5*y-2,t=Mod(y,f),a=11/(2+t),b=-11);
  need(norm(a)==b^2&&a==5-2*t+t^2,"radicand");
  need(subst(x^4-2*trace(a)*x^2-8*b*x+2*trace(a^2)-trace(a)^2,x,2*y+1)==16*g,"quartic");
  need(nfdisc(f)==-31&&nfdisc(g)==-31*11^2,"field discriminants");
  checkray(f,2,1117,[252,369,496]~);
  checkray(f,3,607,[118,515,581]~);
  checkray(g,2,1973,[77,118,257,1519]~);
  print("PASS Artin ray examples")
};
runexamples()
