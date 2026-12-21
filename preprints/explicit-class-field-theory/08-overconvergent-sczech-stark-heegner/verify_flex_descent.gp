\\ Paper 08. Unconditional 3-Selmer bounds by Schaefer--Stoll descent.
\\ Run with gp -fq -s 512M verify_flex_descent.gp
\\ No tables of elliptic curves or BSD values are used.

require_test(ok, msg) = if(!ok, error(msg));

\\ Equality of cube classes is simultaneous at ALL places over three.
local_cube(b,S,u) =
{
  for(i=1,#S, if(!nfislocalpower(b,S[i],u,3), return(0)));
  1
}

principal_generator(b,I) =
{
  my(v = bnfisprincipal(b,I,3), a = nfbasistoalg(b,v[2]));
  require_test(v[1]==0*v[1] && idealhnf(b,a)==idealhnf(b,I), "principal ideal");
  a
}

\\ The quartic involution negates t. At primes above 3 fixed by this
\\ involution an anti-invariant class has valuation divisible by 3.
global_list(b,S,r) =
{
  my(gens=b.fu, I, v=[1], alpha);
  require_test(b.sign==[2,3] && #gens==4 && b.tu[1]==2, "unit rank");
  for(i=1,#b.cyc,
    if(b.cyc[i]%3==0,
      I=idealpow(b,b.gen[i],b.cyc[i]);
      gens=concat(gens,principal_generator(b,I))
    )
  );
  for(i=1,#S,
    for(j=i+1,#S,
      if(S[i].e==S[j].e && S[i].f==S[j].f,
        require_test(b.no%3!=0, "cannot use the class number exponent");
        I=idealpow(b,idealdiv(b,S[i],S[j]),b.no);
        gens=concat(gens,principal_generator(b,I))
      )
    )
  );
  require_test(#gens==r, "wrong list dimension");
  for(i=1,#gens, alpha=gens[i]; v=concat([v,v*alpha,v*alpha^2]));
  v
}

\\ T=(d*u,d*t/2) is the tautological flex. The test point on the
\\ same twist has X=a. Its Y is approximated by w with a certified
\\ Hensel error. A relative error of valuation >2 preserves cube class.
kummer_line(b,S,d,t,u,a) =
{
  my(F=a^3-d*a^2-10*d^2*a-79*d^3/4, w, err, sl, alpha);
  w=lift(sqrt(3^6*F+O(3^30)))/27;
  require_test(w!=0 && valuation(w^2-F,3)>2*valuation(w,3), "Hensel lift");
  err=valuation(w^2-F,3)-valuation(w,3);
  sl=d*(3*u^2-2*u-10)/t;
  alpha=w-d*t/2-sl*(a-d*u);
  require_test(alpha!=0, "zero approximate tangent value");
  for(i=1,#S,
    require_test((err-2)*S[i].e > idealval(b,alpha,S[i]), "cube precision")
  );
  require_test(!local_cube(b,S,alpha), "trivial local generator");
  alpha
}

flex_test(d,h,c,a,r,s) =
{
  my(f=27*x^8-20008*d*x^6+2898918*d^2*x^4-25937424601*d^4);
  my(red=polredbest(f/content(f),1), b=bnfinit(red[1],1), t=red[2], z=t^2/d);
  my(u=-751/248-9*z/496+2501*z^2/9985162-27*z^3/79881296);
  my(S=idealprimedec(b,3), L, alpha, candidates, data);
  require_test(polisirreducible(f) && poldegree(b.pol)==8 && subst(f,x,t)==0,
               "octic field");
  require_test(3*u^4-4*u^3-60*u^2-237*u-21==0 && t^2==d*(4*u^3-4*u^2-40*u-79),
               "tautological flex");
  data=ellglobalred(ellinit([0,-d,0,-10*d^2,-79*d^3/4]));
  require_test(data[1]==11*d^2 && data[3]==c && c%3!=0, "Tamagawa product");
  require_test(bnfcertify(b)==1 && b.no==h, "class group or units");
  L=vecsort(apply(w->[w.e,w.f],S));
  require_test(L==[[2,1],[3,2]] || L==[[2,1],[3,1],[3,1]] || L==[[1,2],[6,1]],
               "unexpected splitting above three");
  alpha=kummer_line(b,S,d,t,u,a);
  candidates=global_list(b,S,r);
  candidates=select(v->local_cube(b,S,v) || local_cube(b,S,v*alpha)
                      || local_cube(b,S,v*alpha^2),candidates);
  require_test(#candidates==3^s, Str("wrong local count at ",d));
  print("d=",d," h=",h," c=",c," S=",L," X=",a,"  ",3^r," -> ",#candidates)
}

verify_flex() =
{
  \\ d, class number, Tamagawa product, local X, list dimension, bound
  my(rows=[
    [1,1,5,1/9,4,0],
    [-4,1,1,0,5,0],
    [-3,1,1,1/4,4,0],
    [-71,2,1,1/9,4,0],
    [-67,1,1,0,5,2],
    [-79,4,10,0,5,1],
    [-107,6,10,1/9,5,1],
    [-7,1,10,0,5,1],
    [-8,1,5,1/9,4,1],
    [316,4,2,1/9,4,1],
    [321,2,2,1/4,4,1],
    [469,12,2,1/9,5,1],
    [568,12,1,1/9,5,1]
  ]);
  for(i=1,#rows, flex_test(rows[i][1],rows[i][2],rows[i][3],
                          rows[i][4],rows[i][5],rows[i][6]));
  print("All thirteen flex-field bounds verified.")
}

iferr(verify_flex(), err, print(err); quit(1));
quit(0);
