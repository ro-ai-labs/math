\\ The five units of E_3 used for the unrestricted conductor-nine test.
\\ Run gp -fq verify_metric_units.gp
{
  my(v=polcompositum(x^3+x-1,x^3-3*x+1,1)[1],t=v[2],w=v[3]);
  if(poldegree(v[1])!=9 || t^3+t!=1 || w^3-3*w+1!=0,error("field"));
  my(b=bnfinit(v[1],1));
  if(bnfcertify(b)!=1 || b.tu[1]!=2 || #b.fu!=5,error("unit group"));
  my(units=[1+t^2,w,-2+w+w^2,
            -4-2*t-3*t^2+w*(t+t^2)+w^2*(2+t^2),
            t^2+w*(2-t)-w^2*(t+t^2)]);
  my(M=matrix(5,5));
  for(j=1,5,
    my(c=bnfisunit(b,units[j]));
    if(#c!=6 || units[j]!=b.tu[2]^c[6]*prod(i=1,5,b.fu[i]^c[i]),
      error("unit reconstruction"));
    for(i=1,5,M[i,j]=c[i]));
  if(abs(matdet(M))!=1,error("index"));
  print("PASS. Degree nine. The five units generate modulo signs.")
}
