\\ PARI/GP 2.13 or later. Run with gp -fq -s 256M verify_tame_elliptic.gp
\\ Check for the final PASS line. GP can recover from a top-level error.
\\ Exact finite arithmetic only. No analytic evaluation of Robert functions.
check(b,msg) = if(!b,error(msg));
certified(f,d,h) = {
  my(B=bnfinit(f,1));
  check(B.disc==d && B.no==h && bnfcertify(B)==1, ["class group", f, d, h]);
  B
};
basefields(K,D,N) = {
  my(x0=Mod(x,K.pol),t=Mod(x,D.pol),I);
  check(abs(bnfisunit(K,x0)[1])==1 && norm(x0)==1,"positive fundamental unit");
  check(x0^8==3*x0-2 && x0^7==1-2*x0^2,"unit residues");
  check(poldisc(K.pol)==-31 && N.sign==[0,3],"normal closure");
  for(i=1,3,
    my(l=[2,3,5][i],d=[3,2,3][i],v=idealprimedec(N,l));
    check(#v*d==6 && vector(#v,j,v[j][4])==vector(#v,j,d), ["local degrees",l])
  );
  check(#idealprimedec(D,2)==2 && #idealprimedec(D,3)==1,"split and inert primes in D");
  I=idealadd(D,2,x);
  check(idealnorm(D,I)==2 && idealpow(D,I,3)==idealhnf(D,t),"dyadic cube");
  check(Mod(lift(t^8-3*t-4),9)==0,"ray extension at nine");
  I=idealpow(D,I,2);
  check(bnrinit(D,I).cyc==[3],"single dyadic prime squared");
  for(j=1,3,
    my(l=[3,31,53][j],J=idealprimedec(D,l)[1]);
    check(bnrinit(D,idealmul(D,I,J)).no==3*(idealnorm(D,J)-1), ["full tame inertia",l])
  );
  I=idealadd(D,5,x-2);
  check(idealnorm(D,I)==5 && bnfisprincipal(D,I,0)[1]%3!=0,"smoothing ideal");
  check(bnrinit(D,8).cyc==[6,2,2] && bnrinit(D,9).cyc==[36,3],"D ray groups");
  check(bnrinit(N,8).cyc==[4,4,2,2,2] && bnrinit(N,9).cyc==[12,3,3,3],"N ray groups");
  for(n=1,6,
    my(T=2^(n-1),U=3^(n-1),A=if(n==1,[],if(n==2,[2],[T,T/2])));
    check(bnrinit(K,2^n).cyc==A,["ordinary dyadic",n]);
    check(bnrinit(K,[2^n,[1]]).cyc==if(n==1,[],concat(A,[2])),["signed dyadic",n]);
    check(bnrinit(K,3^n).cyc==if(n==1,[],[U,U]),["ordinary triadic",n]);
    check(bnrinit(K,[3^n,[1]]).cyc==if(n==1,[2],[2*U,U]),["signed triadic",n])
  );
  print("Certified class numbers (K,D,N) = (1,3,1), smoothing ideal, 32 ordinary and signed ray groups")
};
tameray(K,P) = {
  if(type(P)=="t_MAT",P=idealfactor(K,P)[1,1]);
  my(q=idealnorm(K,P),o=fforder(nfmodpr(K,x,P)),u=(q-1)/lcm(o,gcd(2,q-1)),s=(q-1)/o);
  check(bnrinit(K,P).cyc==if(u==1,[],[u]), ["ordinary tame",q,o]);
  check(bnrinit(K,[P,[1]]).cyc==if(s==1,[],[s]), ["signed tame",q,o]);
  [o,u,s]
};
tamesamples(K) = {
  my(U=[[2,149,82,74,2],[2,617,447,154,4],[2,2017,176,63,16],[3,379,255,21,9]]);
  my(V=[[11,56,82],[190,447,597],[176,267,1574],[186,255,317]]);
  my(c=0);
  for(i=1,#U,
    my(row=U[i],p=row[1],l=row[2],a=row[3],W=Vec(lift(polrootsmod(K.pol,l))),P,R);
    check(isprime(l)&&W==V[i]&&setsearch(W,a), ["split roots",l]);
    if(p==2,check(select(z->kronecker(z,l)==1,W)==[a],["square test",l]));
    P=idealadd(K,l,x-a);
    R=tameray(K,P); c++;
    check(R[1]==row[4] && p^valuation(R[2],p)==row[5] && (l-1)%(p*row[5])==0,["split degree",row])
  );
  forprime(l=2,197,
    my(J=idealprimedec(K,l),v=vector(#J,j,tameray(K,J[j])));
    c+=#J;
    if(l==3,check(vecsort(v)==[[2,1,1],[8,1,1]],"theta at three"));
    if(l==31,check(vecsort(v)==[[15,1,2],[30,1,1]],"theta at 31"));
    if(l==53,check(#J==2 && vecsort(v)[2]==[468,6,6],"degree two example"));
    if(l==61,check(#J==2 && v[1][2]==3 && v[2][2]==3,"type (1,2) with one factor of 3"));
    if(l==97,check(#J==1 && v[1][2]==144,"inert obstruction"));
    if(l==137,check(#J==2 && vecsort(v)[2][2]==3,"negative residue class, exponent one"))
  );
  check(znorder(Mod(28,31))==15 && znorder(Mod(17,31))==30,"ramified roots");
  check(tameray(K,idealadd(K,1117,x-252))[1..2]==[31,18],"split obstruction");
  print(c+1," pairs of ordinary and signed single-prime rays, including the split table")
};
auxpairs(K) = {
  my(T=Mod(x,K.pol),P=360-468*T-83*T^2,U=2*T^2+5);
  my(R=[11,56,82],W=[252,369,496],S=[186,255,317],v,Z=Mod(51,379));
  check(Vec(lift(polrootsmod(K.pol,1117)))==W && vector(3,i,kronecker(W[i],1117))==[1,1,1],"1117 roots");
  check(norm(P)==1117^2 && Mod(lift(P-(2+T+2*T^2)^2),8)==0,"local square");
  check(select(t->subst(lift(P),x,t)%1117==0,W)==[252,496],"support at 1117");
  v=vector(3,i,subst(lift(P),x,R[i])%149);
  check(v==[69,93,41] && apply(t->kronecker(t,149),v)==[1,-1,-1],"symbols at 149");
  check(norm(U)==53 && U^8==637344*T^2+440208*T+934369 && Mod(lift(U^8-7),9)==0,"local cube ratio");
  check(subst(lift(U),x,17)%53==0 && Vec(lift(polrootsmod(K.pol,53)))==[17],"support at 53");
  check(znorder(Z)==3 && lift(Z^2)==327,"root of unity at 379");
  v=vector(3,i,lift(Mod(2*S[i]^2+5,379)^126));
  check(v==[51,327,327],"symbols for U");
  check(vector(3,i,lift((S[i]^2-S[i]*Z^2)^126))==[51,327,1],"symbols for relative unit");
  check(T^2*(T^2+T+1)==1,"norm of relative unit to K");
  Z=Mod(y,y^2+y+1);
  check(polresultant(K.pol,x^2-x*Z^2,x)==-Z^2,"H norm of relative unit");
  check(11%3==2&&kronecker(-31,11)==-1 && #polrootsmod(K.pol,11)==1,"Frobenius type at eleven");
  v=(2*(11^2-1)/3)%3;
  check((v+v)%3==1 && (v+11*v)%3==0 && (4*(11^2-1)/3)%3==1,"Frobenius exponents at eleven");
  print("Both auxiliary pairs, relative unit norms and Frobenius exponents")
};
rotationchecks() = {
  for(p=2,3,
    my(m=p^2);
    for(a=0,m-1,for(b=0,m-1,for(c=0,m-1,
      if((a-b)%p || (b-c)%p,
        my(d=matdet([a,b,c;c,a,b;1,1,1]),want=if(p==2 || (a+b+c)%3,0,1));
        check(valuation(d,p)==want,["split determinant",p,a,b,c]);
        if(p==3,check(vecmin(vector(3,i,valuation(a+b+c-3*[a,b,c][i],3)))==want,["type (1,2)",a,b,c]))
      )
    )))
  );
  for(k=1,4,
    my(d=3^k,S=0,T=0,I=0);
    for(a=0,d-1,for(b=0,d-1,
      if(!a || !b || (a+b)%d==0,S++);
      if(!a,T++);
      if((2*a+b)%3==0,I++)
    ));
    check([S,T,I]==[3*d-2,d,d^2/3],["Kummer plane",d])
  );
  check(1/18+3^(-4)/(1-3^(-2))-3^(-7)/(1-3^(-3))==581/8424,"density summation");
  print("Local determinants, four finite Kummer planes and exact density sum")
};
truncatedrank(cyc,p,u)=sum(i=1,#cyc,min(u,valuation(cyc[i],p)));
mixedrays(K) = {
  my(count=0,omitted=0);
  forprime(p=2,3,
    forprime(l=2,197,
      if(l==p,next);
      my(V=idealprimedec(K,l),a=vector(#V,i,valuation(idealnorm(K,V[i])-1,p)));
      my(u=max(1,vecmax(a)),b=p^(u+if(p==2,2,1)));
      my(base=bnrinit(K,[b,[1]]).cyc,mixed=bnrinit(K,[b*l,[1]]).cyc);
      check(truncatedrank(mixed,p,u)-truncatedrank(base,p,u)==vecsum(a),["full tame kernel",p,l,u]);
      if(p==3,
        my(missing=(#V==1 && l%3==1)||(#V>1 && l%9==1));
        my(rank=if(#V==1,valuation(l-1,3),vecsum(a)-if(vecmax(a)>1 && l%3==1,1,0)));
        check(vecsum(a)-rank==missing,["residual index",l,a]);
        omitted+=missing
      );
      count++
    )
  );
  print(count," signed mixed ray comparisons. Predicted missing coordinates at three: ",omitted)
};
main() = {
  my(f=x^3+x-1,g=x^2-x+8,K=certified(f,-31,1),D=certified(g,-31,3));
  my(N=certified(polcompositum(f,g)[1],-31^3,1));
  my(J=polcompositum(f,x^2+x+1,1)[1],B=certified(J[1],-25947,1));
  my(w=J[2]^2-J[2]*J[3]^2,e=bnfisunit(B,w));
  check(#e==3 && gcd(e[1],e[2])==1,"primitive relative unit");
  check(1/3*1/2+2/3*1/6==5/18,"density of missing inertia");
  basefields(K,D,N);
  tamesamples(K);
  mixedrays(K);
  auxpairs(K);
  rotationchecks();
  print("PASS tame elliptic arithmetic")
};
iferr(main(),E,print(E);quit(1));
