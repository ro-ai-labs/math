\\ Independent arithmetic checks of the tame obstruction.
\\ Run with gp -fq verify_ray_transfers.gp
check(b, msg) = if(!b, error(msg));
{
  my(K=bnfinit(x^2-x+2,1), P, Q, L, w, v, d, N, c, e, f, t, z, h);
  check(bnfcertify(K)==1 && K.no==1 && K.tu[1]==2, "class number or units");
  check(K.disc==-7,"field discriminant");
  P=idealprimedec(K,2);
  check(#P==2 && P[1].f==1 && P[2].f==1, "dyadic splitting");
  check(idealnorm(K,x)==2 && idealnorm(K,1-x)==2, "dyadic generators");
  for(a=3,7,
    N=2^a;
    d=2^(N/2);
    z=Mod(x,polcyclo(N));
    check((1+z^(-N/4))^N==d, "local generator");
    check(ispower(d,N/2) && !ispower(d,N),"power tests");
    Q=0;
    forprime(q=3,100000,
      if((q-1)%(2*N),next);
      t=polrootsmod(x^2-x+2,q);
      if(!#t,next);
      if(kronecker(lift(t[1]),q)!=-1,next);
      Q=q; w=lift(t[1]); break
    );
    check(Q>0 && isprime(Q), "no prime found");
    if(N==8,check(Q==113 && w==43,"published example"));
    check((w^2-w+2)%Q==0 && Mod(w,Q)^((Q-1)/2)==-1, "residue conditions");
    L=bnrinit(K,idealhnf(K,Q,x-w),1);
    check(L.cyc==[(Q-1)/2], "cyclic ray group");
    c=bnrisprincipal(L,x,0)[1];
    e=bnrisprincipal(L,1-x,0)[1];
    check(gcd(c,N)==1 && gcd(e,N)==1,"primitive dyadic ray classes");
    check((N/2*c)%N==N/2 && (N/2*e)%N==N/2,"local signs");
    print("n=",N," q=",Q," pi=",w," |ray|=",L.no," dyadic exponents mod n=", [c%N,e%N]," signs=[-1,-1]")
  );
  print("PASS")
}
