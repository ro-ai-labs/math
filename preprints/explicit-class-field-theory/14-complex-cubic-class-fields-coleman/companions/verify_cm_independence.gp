\\ Independent PARI/GP check of the elementary census and the final eight rows.
\\ Run gp -fq -s 256M verify_cm_independence.gp in the companions directory.
checkcm() = {
  my(Ds=List(), C, B=[15,20,35,40,60,75,115,235], r=Mod(y,y^2-5));
  my(U=[-1,0,0,8,1;1,0,0,6,1;0,0,0,12,1;0,1,0,9,0;0,-1,-1,19,0;-1,0,0,21,0;1,0,0,27,0;0,0,1,39,0]);
  my(P=[2,3,5,11,29,41], T=[7,11,13], N=matrix(6,8), H, v, t, b, delta, z, powers);
  for(d=3,7392,
    if(d%4==0 || d%4==3,
      C=quadclassunit(-d)[2];
      if(#C && vecmax(C)==2,listput(Ds,d))
    )
  );
  if(#Ds!=88 || Ds[88]!=7392,error("elementary census"));
  for(i=1,8,
    H=polclass(-B[i]);
    if(poldegree(H)!=2,error("degree",B[i]));
    t=-polcoef(H,1); delta=poldisc(H);
    if(!issquare(delta/5,&b),error("quadratic field"));
    \\ Choose the root with greater magnitude, the principal singular modulus.
    b=b*sign(t);
    z=(t+b*r)/(t-b*r);
    powers=(-1)^U[i,5]*((1+r)/2)^(2*U[i,4]);
    for(j=1,3,powers*=((T[j]+r)/(T[j]-r))^(3*U[i,j]));
    if(z!=powers,error("principal ratio",B[i]));
    v=abs(polcoef(H,0));
    for(j=1,6,N[j,i]=valuation(v,P[j]));
    if(prod(j=1,6,P[j]^N[j,i])!=v,error("norm",B[i]))
  );
  print("N = ",N);
  forstep(j=1,5,4,
    my(A=matconcat([N;matrix(1,8,k,i,i==j)]));
    if(matrank(A)!=7,error("norm rank"));
    print("Omit ",B[j],", kernel = ",matkerint(A));
    for(mask=0,255,
      my(u=matrix(1,8,k,i,(-1)^bittest(mask,i-1)*U[i,4]));
      if(matrank(matconcat([A;u]))!=8,error("dependence",j,mask))
    )
  );
  print("PASS 88 elementary orders, 8 ratios, and 512 signed rank tests")
};
checkcm()
