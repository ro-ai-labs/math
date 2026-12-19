\\ PARI/GP 2.13 or later. Run with gp -fq -s 512M verify_cubic_ray.gp
\\ Check for the final PASS line. GP can recover from a top-level error.
check(b, msg) = if(!b, error(msg));
certified(f, h) = {
  my(B = bnfinit(f, 1));
  check(B.no == h && bnfcertify(B) == 1, ["class group", f, h]);
  B
};
primary(v, p) = select(x -> x > 1, apply(x -> p^valuation(x,p), v));
verifyfields() = {
  my(fs = [x^3+x-1, x^3-x-1, x^3-x^2-x-1, x^3+4*x+1]);
  my(ds = [-31,-23,-44,-283], hs = [1,1,1,2], B, A, L, c, cp, f, v);
  forprime(p=3,7,
    c = polcyclo(p);
    cp = polsubcyclo(p,(p-1)/2);
    certified(c,1);
    if(p>3, certified(cp,1));
    for(i=1,#fs,
      f = fs[i];
      check(nfdisc(f)==ds[i] && ds[i]%p, ["discriminant",f,p]);
      B = certified(f,hs[i]);
      A = if(p==3, B, certified(polcompositum(f,cp)[1],hs[i]));
      L = certified(polcompositum(f,c)[1], if(i==4 && p==7,4,hs[i]));
      for(n=1,3,
        v = bnrinit(B,p^(n+1)).cyc;
        check(primary(v,p)==[p^n,p^n], ["primary ray",f,p,n,v]);
        if(i==1 && p==3,
          check(v==[p^n,p^n], ["ordinary ray",n,v]);
          v = bnrinit(B,[p^(n+1),[1]]).cyc;
          check(v==[2*p^n,p^n], ["signed ray",n,v])
        )
      );
      print([ds[i],p,"h(K), h(E), h(L), I",[B.no,A.no,L.no,L.no/A.no]])
    )
  );
  f = x^3+x+11;
  check(nfdisc(f)==-3271,"negative control discriminant");
  B = certified(f,2);
  L = certified(polcompositum(f,polcyclo(3))[1],6);
  check(bnrinit(B,9).cyc==[6,3,3],"negative control ray")
};
verifyexample() = {
  my(B=certified(y^3+y-1,1), t=Mod(y,B.pol));
  my(f=x^3-3*x-(t+2*t^2), g=x^3-3*x+1, R);
  my(a=rnfequation(B,x^2+x+1,1), L=certified(a[1],1));
  my(q=a[2], z=x-a[3]*q, w=q^2-q*z^2, coords=bnfisunit(L,w));
  check(q^3+q==1 && z^2+z+1==0, "chosen generators");
  check(w*(q^2-q*z)==1 && w+1/w==q+2*q^2, "relative unit");
  check(abs(norm(z-q^2))==3 && L.tu[1]==6, "norm and roots of unity");
  check(#coords==3 && gcd(coords[1],coords[2])==1, "primitive free coordinates");
  check(bnrinit(B,3).no==1 && bnrinit(B,[3,[1]]).no==2,"bottom ray");
  check(bnrinit(B,9).cyc==[3,3],"degree nine");
  for(i=1,2,
    my(P=if(i==1,f,g));
    check(polisirreducible(rnfequation(B,P)) && rnfisabelian(B,P),["cyclic",P]);
    R = rnfconductor(B,P);
    check(R[1]==[idealhnf(B,9),[0]] && abs(matdet(R[3]))==3,["conductor",P])
  );
  check(nfisincl(rnfequation(B,f),rnfequation(B,g))==0,"distinct cubic fields")
};
{
  verifyexample();
  print("Distinct cyclic cubics of conductor nine verified");
  verifyfields();
  print("PASS: 12 class number tests, 36 primary ray groups, signed rays and negative control")
}
