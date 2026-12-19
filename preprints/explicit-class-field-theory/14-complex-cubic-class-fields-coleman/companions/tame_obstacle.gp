\\ Run with gp -fq tame_obstacle.gp. Check the final PASS.
check(b,msg)=if(!b,error(msg));
checksingle()={
  my(B=bnfinit(y^2-y+3,1));
  check(bnfcertify(B)==1 && B.no==1 && bnrinit(B,2).cyc==[3],"D=-11 ray");
  B=bnfinit(y^2-y+15,1);
  check(bnfcertify(B)==1 && B.cyc==[3] && bnrinit(B,2).cyc==[9],"D=-59 ray");
  check(idealpow(B,idealhnf(B,3,y),3)==idealhnf(B,3+y),"D=-59 relation");
  print("ray groups modulo 2 at -11 and -59 have types [3] and [9]")
};
verify()={
  checksingle();
  my(f=y^2+5,B=bnfinit(f,1),t=Mod(y,f),a=1+8*t,b=-111-32*t);
  my(v=idealhnf(B,3,t-1),u=idealhnf(B,107,t-40),w=idealhnf(B,163,t-22));
  my(d=idealmul(B,idealmul(B,v,u),w),P=idealprimedec(B,2),T,H);
  check(B.no==2 && bnfcertify(B)==1,"class group");
  check([idealnorm(B,v),idealnorm(B,u),idealnorm(B,w)]==[3,107,163],"norms");
  for(i=1,4,check(bnfisprincipal(B,[v,u,w,d][i],0)==[1]~,"nonprincipal"));
  check(idealhnf(B,a)==idealmul(B,v,u) && idealhnf(B,b)==idealmul(B,u,w),"support");
  check(#P==1,"unique dyadic prime");
  for(i=1,2,
    my(c=[a,b][i],g=x^2-x+(1-c)/4);
    check(valuation(lift(c-1),2)>=3 && nfislocalpower(B,P[1],c,2),"dyadic splitting");
    check(poldisc(g)==c && rnfdisc(B,g)[1]==idealhnf(B,c),"quadratic integral basis");
    check((Mod(x,g)^2-Mod(1-x,g)^2)^2==c,"normal basis discriminant");
  );
  check(rnfdisc(B,x^2-a*b)[1]==idealmul(B,v,w),"third conductor");
  T=(x^2-a-b)^2-4*a*b;
  check(polisirreducible(rnfequation(B,T)),"biquadratic degree");
  H=rnfpseudobasis(B,T);
  check(H[3]==idealpow(B,d,2) && !rnfisfree(B,H),"quartic discriminant and nonfreeness");
  print("quadratic conductor norms 321, 17441, 489");
  print("quartic discriminant norm ",idealnorm(B,H[3]),", nonfree over Z[sqrt(-5)]");
  print("PASS tame obstacle")
};
verify()
