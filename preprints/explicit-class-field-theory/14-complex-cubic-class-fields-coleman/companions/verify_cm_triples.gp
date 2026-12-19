\\ Independent arithmetic check of the two three-term tables.
\\ Run gp -fq -s 256M verify_cm_triples.gp
normrows(X) = {
  my(P=factor(prod(i=1,#X,abs(X[i])))[,1]);
  matrix(#P,#X,i,j,valuation(X[j],P[i]))
};

quadratics() = {
  my(D=[15,20,35,40,60,75,115,235], r=Mod(y,y^2-5), F=nfinit(y^2-5));
  my(X=vector(8), A=matrix(4,8), T=[7,11,13], u=((1+r)/2)^2);
  my(H,b,t,z,w,P,v,L=List(),N);
  for(i=1,8,
    H=polclass(-D[i]);
    if(poldegree(H)!=2 || !issquare(poldisc(H)/5,&b),error("field",D[i]));
    t=-polcoef(H,1);
    X[i]=(t+b*sign(t)*r)/2;
    if(subst(H,x,X[i])!=0,error("root"));
    z=X[i]/conj(X[i]);
    for(j=1,3,
      w=(T[j]+r)/(T[j]-r);
      P=idealprimedec(F,(T[j]^2-5)/4)[1];
      A[j,i]=idealval(F,z,P)/idealval(F,w,P);
      z/=w^A[j,i]
    );
    for(k=-80,80,if(z==u^k || z==-u^k,A[4,i]=k;break));
    if(z!=u^A[4,i] && z!=-u^A[4,i],error("unit",D[i]))
  );
  w=(7+r)/2;
  if(X[3]!=-2^15*5*r*u^6 || X[6]!=-2^15*3^3*r*((1+r)/2)^21*conj(w)^3 || X[7]!=-2^15*3^3*5*r*((1+r)/2)^27*w^3,error("introductory identities"));
  N=normrows(apply(norm,X));
  forvec(I=[[1,8],[1,8],[1,8]],
    if(matrank(vecextract(N,"..",I))!=3,error("norm rank",I));
    v=matkerint(vecextract(A,"..",I));
    if(#v==0,next);
    if(#v!=1,error("nullity",I));
    v=v[,1]~;
    if(v[1]<0,v=-v);
    z=prod(j=1,3,X[I[j]]^v[j]);
    if(z==-conj(z),v*=2;z=z^2);
    if(z!=conj(z) || z==1,error("rationality",I));
    for(k=0,7,
      w=prod(j=1,3,if(bittest(k,j-1),conj(X[I[j]])^(-v[j]),X[I[j]]^v[j]));
      if(w!=conj(w) || w==1,error("signs",I,k))
    );
    listput(L,concat(vector(3,j,D[I[j]]),v)),2
  );
  if(X[3]^4/(X[6]*X[7])!=671088640000/970299,error("example"));
  if(Mat(vector(#L,i,L[i])~)!=[15,20,35,12,12,-14;15,20,75,27,13,-14;15,20,115,3,5,-2;15,35,75,24,26,-24;15,35,115,24,-70,24;15,75,115,48,-35,13;20,35,75,8,-18,8;20,35,115,8,14,-8;20,75,115,16,7,-9;35,75,115,4,-1,-1],error("triple list",L));
  print("PASS 56 supports, 10 rational products, all 80 sign choices")
};

rationals() = {
  my(D=List(),X=List(),Y=List(),L=List(),H,N,v,z);
  \\ Class numbers one and two end at absolute discriminants 163 and 427.
  for(d=4,427,if(d%4==0 || d%4==3,
    if(qfbclassno(-d)>2,next);
    H=polclass(-d);
    if(poldegree(H)==1,listput(D,d);listput(X,-polcoef(H,0)),listput(Y,polcoef(H,0)))
  ));
  if(#D!=12 || #Y!=29,error("class numbers"));
  N=normrows(concat(Vec(X),Vec(Y)));
  for(i=1,12,for(j=i+1,41,if(matrank(vecextract(N,"..",[i,j]))!=2,error("rank",i,j))));
  forvec(I=[[1,12],[1,12],[1,12]],
    v=matkerint(vecextract(N,"..",I));
    if(#v==0,next);
    if(#v!=1,error("nullity",I));
    v=v[,1]~;
    if(v[1]<0,v=-v);
    z=prod(j=1,3,X[I[j]]^v[j]);
    if(z==-1,v*=2);
    if(prod(j=1,3,X[I[j]]^v[j])!=1,error("rational relation",I));
    listput(L,concat(vector(3,j,D[I[j]]),v)),2
  );
  if(Mat(vector(#L,i,L[i])~)!=[4,11,19,5,3,-5;7,11,12,30,8,-30;7,11,43,5,6,-5;7,12,43,14,-18,4;11,12,43,28,30,-30],error("rational list",L));
  print("PASS all 66 rational pairs, 348 quadratic norms with rational entries and 220 rational triples")
};
quadratics()
rationals()
