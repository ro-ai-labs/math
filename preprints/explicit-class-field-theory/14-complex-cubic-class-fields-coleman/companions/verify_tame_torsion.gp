\\ Run with gp -fq -s 256M verify_tame_torsion.gp. Check the final PASS.
depthcount(cyc,r)=sum(i=1,#cyc,min(r,valuation(cyc[i],5)));
verify_tame(f,u,s)={
  my(B=bnfinit(f,1),v=Mod(u,f),res=matrix(2,3),t,c,mr,a,r,z,pp,yr,actual,expected);
  if(B.no!=1 || bnfcertify(B)!=1 || abs(bnfisunit(B,v)[1])!=1,error("certification"));
  if(valuation(lift(v^24-1),5)!=s+1 || poldisc(f)%5==0,error("relation"));
  forprime(q=2,5000,
    if(q%5!=1 || poldisc(f)%q==0,next);
    a=valuation(q-1,5);
    if(a>2,next);
    pp=idealprimedec(B,q);
    for(j=1,#pp,
      if(pp[j].f!=1,next);
      t=nfmodpr(B,v,pp[j]);
      c=valuation(fforder(t),5);
      expected=if(c==0,0,max(0,s+c-a));
      actual=-1;
      for(r=a,a+s,
        mr=bnrinit(B,5^(r+1)).cyc;
        yr=bnrinit(B,idealmul(B,5^(r+1),pp[j])).cyc;
        if(depthcount(yr,r)-depthcount(mr,r)==a,actual=r-a;break)
      );
      if(actual!=expected,error([f,q,j,a,c,actual,expected]));
      res[a,actual+1]++
    )
  );
  print([f,res])
};
main()={
  verify_tame(x^3+x+7,x^2-3,0);
  verify_tame(x^3-x^2-3*x-17,-7*x^2+42*x-62,1);
  verify_tame(x^3-4*x+13,-10*x^2-48*x-55,2);
  print("PASS tame torsion")
};
main()
