\\ Exact tests for two totally imaginary bases with p only partially split.
\\ GP 2.13.x   gp -fq -s 256M verify_ray_wedges.gp
requiretest(condition,msg) = {if(!condition,error(msg))};
exteriorpair(a,b)={
  my(m=#a,v=vector(m*(m-1)/2),k=1);
  for(i=1,m-1,for(j=i+1,m,v[k]=a[i]*b[j]-a[j]*b[i];k++)); v~
};
octictest()={
 my(f=x^8+2*x^4-x^3+2*x+1,p=19,F=bnfinit(f,1),P=idealprimedec(F,p),W,starts,U,Z,k,M,D,H,V,nlines,indices);
 requiretest(polisirreducible(Mod(1,7)*f) && polsturm(f)==0,"signature and irreducibility");
 requiretest(F.disc==370727545 && poldisc(f)==F.disc && issquarefree(F.disc),"discriminant");
 requiretest(F.no==1 && bnfcertify(F)==1,"octavic class number");
 requiretest(vector(#P,i,P[i].f)==[1,1,1,1,2,2],"splitting at 19");
 W=vector(6,i,nfmodprinit(F,P[i]));
 starts=vector(6);
 U=F.fu;
 Z=matrix(8,9);
 for(j=1,9,
   my(a,b,c);
   if(j<=3,a=U[j],a=nfbasistoalg(F,bnfisprincipal(F,P[j-3],3)[2]));
   \\ For b=a^(p^2-1), (b-b^2)/p is log(a)/p mod p at
   \\ the unit places, and zero mod p at the nonunit place.
   b=Mod(Mod(lift(a),p^2),f)^(p^2-1);
   c=liftall(b-b^2)/p;
   requiretest(denominator(c)==1,"integral log tuple");
   k=1;
   for(i=1,6,
      my(t=nfmodpr(F,c,W[i]));
      starts[i]=k;
      Z[k,j]=trace(t);k++;
      if(P[i].f==2,Z[k,j]=trace(t*nfmodpr(F,Mod(x,f),W[i]));k++);
   );
 );
 V=Z[,1..3];
 requiretest(matrank(V)==3,"saturated global logarithms");
 M=matker(V~)~;
 requiretest(matsize(M)==[5,8] && M*V==0,"ray projection");
 H=-M*Z[,4..9];
 D=matrix(10,10);
 k=1;
 for(i=1,6,
   my(e=M[,starts[i]],h=H[,i]);
   D[,k]=exteriorpair(e,h);k++;
   if(P[i].f==2,
      my(e2=M[,starts[i]+1]);
      D[,k]=exteriorpair(e2,h);
      D[,k+1]=exteriorpair(e,e2);
      k+=2;
   );
 );
 requiretest(matrank(M[,5..8])==4,"two independent local summands");
 requiretest(vecprod(vector(4,j,if(M[,j]==0,0,1)))==1,"rank one inertia");
 requiretest(matdet(D)!=0,"all ten exterior relations");
 requiretest(matrank(Mat([M[,6],M[,8]]))==2,"two independent trace kernels");
 indices=[1,2,3,4,5,5,6,6];
 nlines=0;
 for(mask=0,63,
   my(t=vector(8,i,bittest(mask,indices[i]-1)),C=M*matdiagonal(t));
   nlines+=(-1)^hammingweight(mask)*(p^(5-matrank(C))-1)/(p-1);
 );
 requiretest(nlines==110194,"projective direction count");
 print("Totally ramifying directions: ",nlines," of ",(p^5-1)/(p-1));
 print("S8, p=19. Class number 1. Log matrix = ",lift(Z));
 print("Projection = ",lift(M));
 print("Exterior relation determinant = ",matdet(D));
};
cyclotest()={
 my(f=polsubcyclo(11,5),F=bnfinit(f,1),J=bnfinit(polcyclo(11),1),p=3,U=F.fu,M);
 requiretest(J.no==1 && bnfcertify(J)==1,"cyclotomic class number");
 requiretest(znorder(Mod(3,11))==5,"two primes over three");
 for(i=1,#U,requiretest(abs(norm(U[i]))==1,"norm of real unit"));
 M=Mat(vector(#U,i,nfalgtobasis(F,(U[i]^(p^5-1)-1)/p)));
 requiretest(matrank(Mod(M,p))==4,"full trace-zero real logarithms");
 print("Q(zeta_11), p=3. Class number 1, real log rank 4.");
};
{ octictest();cyclotest();print("PASS"); }
