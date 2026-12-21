\\ Paper 07. Exact field operations and saturation of the conductor-359 orbit.
\\ Run from python/scripts with gp -fq -s 128M verify_paper7_index359.gp.
\\ The polynomial and the upper bound on the index are proved using Arb.
check(ok,msg)=if(!ok,error(msg));

\\ The input polynomial has a unique root in the reflection field.
abscissa359() = Polrev([-1868162590335016649147,12700710492401121672489,-40798924683216747716401,82282454330439122384206,-116778481610712822308757,123914835826767132881893,-101958366423164418159458,66584791226209481211333,-35036707803781175364743,14994156489110527711166,-5244367609516992315640,1500629106192803842884,-350291623336173947185,66227199493413411089,-10012080308184540257,1185157081471063539,-106147031851121431,6782747821266386,-276182347208086,5393407061641]);

field359() = x^19 + 2*x^18 + 2*x^17 + 2*x^16 - 3*x^15 - 14*x^14 - 7*x^13 + 22*x^12 + 30*x^11 + 9*x^10 + 5*x^9 + 2*x^8 - 51*x^7 - 90*x^6 - 19*x^5 + 91*x^4 + 113*x^3 + 59*x^2 + 14*x + 1;

rotation359(f,F) = {
  my(q, a, b, s=Mod(x,x^2+359), theta=Mod(y,F.pol), orbit=vector(19), z);
  check(polisirreducible(f), "Field polynomial");
  check(F.disc == -359^9 && F.sign == [1,9], "Field discriminant or signature");
  check(valuation(poldisc(f),359)==9, "Index at 359");
  my(fac = factor(Mod(f,359)));
  check(vecsort(Vec(fac[,2])) == concat([1], vector(9,i,2)) &&
        vecmax([poldegree(g) | g <- fac[,1]]) == 1, "Ramification");
  q = select(g -> poldegree(g)==2, Vec(nffactor(F,f)[,1]))[1];
  a = -polcoef(q,1)/2;
  b = nfroots(F,x^2+poldisc(q)/(4*359))[1];
  check(subst(f,x,a+s*b)==0, "Conjugate of theta");
  z = theta+0*s;
  for(j=1,19,
    orbit[j] = z;
    z = subst(lift(a),y,z) + s*subst(lift(b),y,z);
  );
  check(z==theta && #Set(orbit)==19, "Rotation order");
  return(orbit);
}

fixed359(P) = {
  my(Q = subst(lift(P,x),x,0));
  check(P==Q, "Not fixed by reflection");
  return(Q);
}

points359(F,E,orbit) = {
  my(g=abscissa359(),roots=nfroots(F,g),a,Q,A,V,W,U);
  check(#roots==1 && polisirreducible(g), "Abscissa field");
  a=roots[1];
  Q=[a,nfroots(F,x^2+(a+1)*x-a^3+23*a-39)[1]];
  check(ellisoncurve(E,Q) && subst(g,x,a)==0, "Heegner point");
  roots=nfroots(F,x^4+45*x^2-314*x+467-a*(4*x^3+x^2-90*x+157));
  check(#roots==1, "Half abscissa");
  a=roots[1];
  A=[a,nfroots(F,x^2+(a+1)*x-a^3+23*a-39)[1]];
  if(ellmul(E,A,2)!=Q, A=ellneg(E,A));
  check(ellisoncurve(E,A) && ellmul(E,A,2)==Q, "Half of Q");
  check(!#nfroots(F,x^4+45*x^2-314*x+467-a*(4*x^3+x^2-90*x+157)), "Second half");
  V=vector(19,i,subst(lift(A),y,orbit[i]));
  W=vector(10,i,if(i==1,A,fixed359(elladd(E,V[i],V[21-i]))));
  U=[3,-1];
  my(T=[0]);
  for(i=1,10,T=elladd(E,T,W[i]));
  check(T==ellmul(E,U,2) || T==ellmul(E,U,-2), "Trace of A");
  return(liftall(W));
}

\\ The quotient by the degree-nine real cyclotomic polynomial.
tests359(D,l) = {
  my(v=List(),facs=factormod(D,l)[,1],r=Mod(u,u^19-1));
  for(i=1,#facs,
    my(g=facs[i],h,z);
    if(l^poldegree(g)>1000000, next);
    h=(Mod(1,l)*D) \ g;
    check(h*g==Mod(1,l)*D, "Factor complement");
    z=lift((2-r-1/r)*subst(lift(h),x,r+1/r));
    for(k=1,9,check(polcoef(z,k)==polcoef(z,19-k),"Symmetry"));
    listput(v,vector(10,j,polcoef(z,j-1)%l));
  );
  return(Vec(v));
}

verify_reduction359(q,l,f,W,tests) = {
  my(roots=polrootsmod(f,q),M,B,Eq=ellinit([1,0,1,-23,39],q),N);
  \\ A nonzero point killed by l proves the divisibility. When the
  \\ Hasse interval admits multiple candidates, count the points directly.
  if(l^2>16*q,
    N=l*round((q+1)/l);
    check((N-q-1)^2<=4*q, "Hasse interval"),
    check(q<=22807, "Unexpected direct point count");
    N=q+1+sum(a=0,q-1,kronecker(4*a^3+a^2-90*a+157,q));
  );
  check(#roots==1 && N%l==0, "Residue field and cofactor");
  M=subst(W,y,roots[1]);
  for(i=1,10,check(ellisoncurve(Eq,M[i]), "Reduced reflection sum"));
  B=vector(10,i,ellmul(Eq,M[i],N/l));
  for(j=1,#tests,
    my(P=[0]);
    for(i=1,10,
      if(tests[j][i], P=elladd(Eq,P,ellmul(Eq,B[i],tests[j][i])));
    );
    check(P!=[0], Str("Vanishing test at ",l," using ",q));
    if(j==1, check(ellmul(Eq,P,l)==[0], "Order of the first witness"));
  );
}


\\ Read two decimal integers per line without evaluating the data as GP code.
integer359(s) = {
  my(d=Vec(Vecsmall(s)));
  check(#d>0 && vecmin(d)>=48 && vecmax(d)<=57, "Invalid digit");
  return(fromdigits(apply(t->t-48,d)));
}

verify_index359() = {
  my(f=field359(), F=nfinit(subst(f,x,y)), orbit=rotation359(f,F));
  my(W=points359(F,ellinit([1,0,1,-23,39]),orbit), den=denominator(W,1)*poldisc(f));
  my(D=x^9+x^8-8*x^7-7*x^6+21*x^5+15*x^4-20*x^3-10*x^2+5*x+1);
  my(r=Mod(u,u^19-1), h=r+1/r, b=r*sum(k=0,18,(-r^2)^k));
  my(data=readstr("../results/paper7_359_witnesses.txt"), idx=0, count=0);
  check(x^9*subst(D,x,x+1/x)==polcyclo(19), "Real cyclotomic polynomial");
  check(h*b==2 && polresultant(u^19-1,u^2+1)==2, "Integral generator");
  for(k=0,18,check(abs(polcoef(lift(b),k))==1, "Parity of the inverse"));
  forprime(l=2,1000000,
    if(l==19, next);
    my(tests=tests359(D,l), pair, q);
    if(!#tests, next);
    idx++;
    count+=#tests;
    pair=strsplit(data[idx]," ");
    check(#pair==2 && integer359(pair[1])==l, Str("Missing witness for ",l));
    q=integer359(pair[2]);
    check(q>3 && isprime(q) && kronecker(-359,q)==-1 && den%q,
          Str("Invalid auxiliary prime ",q));
    verify_reduction359(q,l,f,W,tests);
  );
  check(idx==#data && idx==8735 && count==78575, "Coverage");
  print("Index verified at ",idx," primes by ",count," factor tests.");
}

iferr(verify_index359(),e,print(e);quit(1));
