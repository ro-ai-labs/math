\\ Run from this directory with gp -q -f -s 512M periods.gp.
\\ Only K, q, and the cyclotomic moduli enter these Hecke computations.
default(realprecision,166);
K=bnfinit(y^3+y-1,1);
q=idealhnf(K,11,y-9);
B=bnrinit(K,[q,[1]],1);
if(B.cyc!=[2] || !bnfcertify(K),error("unexpected ray group or uncertified base"));
dl(n,m)={
  for(j=0,m-1,if((n-2^j)%(3*m)==0 || (n+2^j)%(3*m)==0,return(j)));
  error("not a unit at 3")
};
twists(m,exps)={
  my(C=bnrinit(K,[3*m*q,[1]],1),cy=C.cyc,aa,bb,v);
  aa=vector(#cy,j,cy[j]*bnrisprincipal(B,C.gen[j],0)[1]/2);
  bb=vector(#cy,j,cy[j]*dl(idealnorm(K,C.gen[j]),m)/m);
  print("ray group ",cy," quadratic ",aa," cyclotomic ",bb);
  v=vector(#exps);
  for(k=1,#exps,
    my(ch=vector(#cy,j,(aa[j]+exps[k]*bb[j])%cy[j]));
    if(bnrconductor(C,ch)!=C.mod,error("conductor mismatch"));
    v[k]=lfun([C,ch],0,1);
    print("m=",m," k=",exps[k]," derivative ",v[k])
  );
  v
};
{
  my(l0=lfun([B,[1]],0,1),l3=twists(3,[1]),l9=twists(9,[1,2,4]));
  DATA=[l0,l3[1],l9[1],l9[2],l9[3]];
  print("DATA = ",DATA,";")
}
