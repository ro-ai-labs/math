\\ Exact cyclic cubic input over Q(theta), theta^3+theta=1.
\\ Run gp -fq verify_cubic_c3_twist.gp and check the final PASS.
\\ The lowercase variables z, y, x are in increasing order of priority.
\\ The tests of the complex neighbourhood use signs of rational norms,
\\ not floating-point approximations to algebraic numbers.

check(ok, msg) = if(!ok, error(msg));
barZ(a) = subst(lift(a), y, Mod(y^2,y^2+y+1));
realAbs2(a) = if(a == 0, 0, norm(a)/a);
res(a, q, theta, zet) = subst(subst(liftall(a), y, Mod(zet,q)), z, Mod(theta,q));
raylog(a) = {
  my(T=lift((a^8-1)/3));
  check(denominator(T)==1,"residue exponent");
  vector(3,i,polcoef(T,i-1,z))~ * Mod(1,3)
};

certify() = {
  my(F=z^3+z-1, K=bnfinit(F,1), th=Mod(z,F), zz=Mod(y,y^2+y+1));
  my(R=bnrinit(K,9,1), T=th+2*th^2, w=th^2-th*zz^2, Q=x^3-3*x-T, D);
  my(k=(250+46*th+146*th^2+(33+20*th+4*th^2)*zz)/81);
  my(kb=barZ(k), u=w*k^3, v=barZ(u), p, q, S, H, J, mu);
  my(b, A, O, m, n, Xpoly, alphas, table, a, ray, i, j, l, P, z0, t0, U, V, B);
  check(K.disc==-31 && K.no==1 && bnfcertify(K)==1, "base");
  check(R.cyc==[3,3] && bnrinit(K,3).no==1, "ray groups");
  check(th^8==3*th-2 && th^4==th-th^2, "unit classes");
  check((F-(z+1)*(z^2-z-1))*Mod(1,3)==0 && #polrootsmod(z^2-z-1,3)==0, "factorization at three");
  check(-vecsum(raylog(1+3*(th^2-th-1)))!=0 && -vecsum(raylog(1+3*(th+1)^2))!=0, "both conductor steps");
  check(w*barZ(w)==1 && w+barZ(w)==T && T^2+3*th^2==4, "unit descent");
  check(poldisc(Q)==81*th^2 && polisirreducible(rnfequation(K,Q)), "cyclic cubic");
  D=rnfconductor(K,Q);
  check(D[1]==[idealhnf(K,9),[0]] && abs(matdet(D[3]))==3, "conductor");
  check(rnfdisc(K,Q)[1]==idealhnf(K,81), "relative discriminant");

  \\ Real embedding of S equals |u-1|^2+|v-1|^2 at the designated complex place.
  p=polcoef(lift(u-1),0,y); q=polcoef(lift(u-1),1,y);
  check(u==1+p+q*zz && v==1+p+q*zz^2, "two embeddings");
  S=(realAbs2(2*p-q)+3*realAbs2(q))/2;
  check(norm(1/640000-S)>0 && norm(S)>0, "complex radii");
  check(6/800+2/800^2<1/128, "tensor bound");
  check(2/799<1/127, "coefficient bound");
  check(3^108 < (4096*3*9/2)^9*31^3*729^2 && (4096*3*9/2)^9*31^3*729^2 < 3^117, "box Q");
  check((250+2*46+4*146+33+2*20+4*4)/81 < 13 && (6*13^3)^2 < 2*10^8, "house bounds");
  check(3^26*2*10^8 < 4*(2*3^14)^7, "box H");
  check(res(w,37,12,10)^12==Mod(26,37), "order three");
  H=[1,1,1;1,v,u*v;1,u*v,u];
  for(i=0,2,for(j=0,2,for(l=0,2,
    check(H[i+1,j+1]*H[(i+j)%3+1,l+1]==H[j+1,l+1]*H[i+1,(j+l)%3+1],"cocycle")
  )));
  J=matrix(3,3,i,j,sum(a=0,2,sum(l=0,2,H[a+1,l+1]*zz^(-a*(i-1)-l*(j-1))))/9);
  for(i=1,3,for(j=1,3,
    check(J[i,j]==barZ(J[i,j]) && poldegree(lift(J[i,j]),y)<=0,"rational descent");
    check(denominator(liftall(3^26*J[i,j]))==1, "common denominator")
  ));

  \\ Work in the formal extension b^3=w. The three choices of b cycle the orbit.
  b=Mod(x,x^3-w);
  A=[1,k*kb^2/b,k^2*kb*b];
  check(A[2]^3==u*v^2 && A[3]^3==u^2*v && A[2]*A[3]==u*v, "Kummer powers");
  for(i=0,2,for(j=0,2,
    check(A[i+1]*A[j+1]==H[i+1,j+1]*A[(i+j)%3+1],"coboundary")
  ));
  O=vector(3,i,sum(j=0,2,A[j+1]*zz^(j*(i-1)))/3);
  check(vecsum(O)==1,"trace one");
  m=polcoef(lift(u*v),0,y); n=polcoef(lift(u+v),0,y);
  check(m==u*v && n==u+v,"norm and trace in K");
  Xpoly=((3*x-1)^3-3*m*(3*x-1)-m*n)/27;
  for(i=1,3,
    check(subst(Xpoly,x,O[i])==0,"orbit polynomial");
    check(subst(lift(O[i]),x,b*zz^2)==O[i%3+1],"Galois labels");
    check(sum(j=1,3,O[j]*zz^(-(i-1)*(j-1)))==A[i],"Fourier inversion")
  );
  check(poldisc(Xpoly)!=0,"distinct conjugates");
  check(denominator(liftall(3^39*subst(Xpoly,x,x/3^13)))==1, "denominator of generator");

  \\ The first two primes generate the full ordinary ray group. The third is a check.
  alphas=[1+2*th,1+3*th,1+2*th+3*th^2];
  table=[13,6,3,5,1,0;37,12,10,9,33,1;43,5,6,14,5,2];
  ray=matconcat([raylog(th),raylog(alphas[1]),raylog(alphas[2])]);
  check(matdet(ray)!=0 && raylog(alphas[3])==-(raylog(alphas[1])+raylog(alphas[2])), "ray labels");
  B=matrix(2,2,i,j,bnrisprincipal(R,idealhnf(K,alphas[j]),0)[i]);
  check(matdet(B)%3!=0,"independent primes by PARI");
  for(i=1,3,
    a=alphas[i]; q=table[i,1]; t0=table[i,2]; z0=table[i,3];
    check(isprime(q) && abs(norm(a))==q && q%3==1, "degree-one prime");
    check(subst(F,z,t0)%q==0 && res(a,q,t0,z0)==0 && (z0^2+z0+1)%q==0, "reduction");
    U=res(u,q,t0,z0); V=res(v,q,t0,z0);
    check(U==table[i,4] && V==table[i,5] && U*V!=0, "Kummer reductions");
    check((U*V^2)^((q-1)/3)==Mod(z0,q)^table[i,6], "Frobenius character");
    check((U^2*V)^((q-1)/3)==Mod(z0,q)^(2*table[i,6]), "inverse character");
    check(-vecsum(raylog(a))==table[i,6], "ray character");
    print("q, theta, zeta, u1, u2, Frobenius exponent = ",table[i,])
  );
  print("PASS cubic base, ordinary ray conductor 9, cyclic transfer, trace one, cocycle and Frobenius")
};
certify()
