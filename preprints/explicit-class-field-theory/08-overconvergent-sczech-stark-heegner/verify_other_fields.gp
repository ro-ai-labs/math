\\ Paper 08, Lemma "Three descent fields".  PARI/GP 2.13.3 or later.
\\ Run with gp -fq -s 128M verify_other_fields.gp
\\ All tests apply to the untwisted 11a1.  No analytic rank input here.

check(ok, msg) = if(!ok, error(msg));

\\ E0 has a rational 5-isogeny to E.  The four witnesses on E0
\\ come from intersecting the lines below with the cubic.
cubic_point(i, f) =
{
  my(E0 = ellinit([0,-1,1,0,0]), E = ellinit([0,-1,1,-10,-20]));
  my(t = Mod(x, f), u, v, iso, X, P, primes, orders, q, m);
  u = [-2*t^2+t+9, (-2*t^2+t+10)/4, (t+1)/4, t+3][i];
  v = [3*u-2, (12*u-9)/8, -7/8, 3*u-5][i];
  check(ellisoncurve(E0, [u,v]), "wrong cubic point");
  check(ellorder(E0, [0,0]) == 5, "wrong kernel");
  iso = ellisogeny(E0, [0,0]);
  check(iso[1] == E[1..5], "wrong target curve");
  X = (x^5-2*x^4+3*x^3-2*x+1)/(x^2-x)^2;
  check(iso[2][1]/iso[2][3]^2 == X, "wrong abscissa map");
  check(2*iso[2][2]/iso[2][3]^3+1 == (2*y+1)*deriv(X,x), "wrong ordinate map");
  P = ellisogenyapply(iso[2], [u,v]);
  check(ellisoncurve(E,P) && ellmul(E,P,5) != [0], "5-torsion or bad image");
  primes = [[17,23],[7,23],[17,59],[17,37]][i];
  orders = [[20,25],[10,25],[20,55],[20,35]][i];
  for(j=1,2,
    q = primes[j]; m = orders[j];
    check(poldisc(f)%q && #polrootsmod(f,q), "no degree-one place");
    check(ellcard(E,q) == m && m%primes[3-j], "bad reduction check")
  );
  check(gcd(orders) == 5, "torsion bound");
}

\\ A square class with even valuations everywhere comes from a unit
\\ or a lift of Cl(L)[2].  If I has even order n, use (a) = I^n.
global_classes(b) =
{
  my(gens = concat([b.tu[2]], b.fu), Ipow, v, a, classes = [1]);
  for(j=1,#b.cyc,
    if(b.cyc[j]%2 == 0,
      Ipow = idealpow(b,b.gen[j],b.cyc[j]);
      v = bnfisprincipal(b,Ipow,3);
      check(v[1] == 0*v[1], "principalization failed");
      a = nfbasistoalg(b,v[2]);
      check(idealhnf(b,a) == idealhnf(b,Ipow), "incorrect generator");
      gens = concat(gens,a)
    )
  );
  for(j=1,#gens, classes = concat(classes,classes*gens[j]));
  if(b.sign[1],
    \\ Any real embedding of a subfield extends to a real one here.
    classes = select(a -> !polsturm(minpoly(a),[-oo,0]),classes)
  );
  classes
}

\\ At w above v | 2, the local field L_w has odd degree 3 over J_v.
\\ Thus g(u) in J_v is a square iff it is a square in L_w.  Test
\\ independence of the Kummer images in L_w^*/(L_w^*)^2.
local_classes(b, w, t, r) =
{
  my(e = w[3]/3, f = w[4], abscissae, classes = [1], u, g, a);
  if(e==1 && f==1, abscissae = [2],
     e==1 && f==2, abscissae = [2*t,2*t^2],
     e==1 && f==3, abscissae = [2,2*t,2*t^2],
     e==2 && f==1, abscissae = [t,t^2],
     error("unexpected local type"));
  for(j=1,#abscissae,
    u = abscissae[j];
    g = 4*u^3-4*u^2-40*u-79;
    check(g != 0 && nfislocalpower(b,w,g,2), "not a local abscissa");
    a = u-r/2;
    check(!#select(y -> nfislocalpower(b,w,a*y,2),classes), "dependent images");
    classes = concat(classes,classes*a)
  );
  check(#classes == 2^(e*f), "incomplete local image");
  classes
}

descent(name, f, h, count, bound) =
{
  my(C = x^3-2*x^2-40*x-158, parts = polcompositum(f,C,1));
  my(b,t,r,glob,ws,localset,w);
  check(#parts==1 && poldegree(parts[1][1])==3*poldegree(f), "bad compositum");
  t = parts[1][2]; r = parts[1][3];
  b = bnfinit(parts[1][1],1);
  check(bnfcertify(b)==1 && b.no==h, "class group or unit certification");
  glob = global_classes(b);
  check(#glob == count, "incorrect global count");
  ws = idealprimedec(b,2);
  for(j=1,#ws,
    w = ws[j];
    localset = local_classes(b,w,t,r);
    glob = select(a -> #select(y -> nfislocalpower(b,w,a*y,2),localset),glob)
  );
  check(#glob == 2^bound, "unexpected final count");
  print(name, "  h=", h, "  candidates ", count, " -> ", #glob)
}

verify_fields() =
{
  my(D = [316,321,469,568]);
  my(F = [x^3-x^2-4*x+2,x^3-x^2-4*x+1,x^3-x^2-5*x+4,x^3-x^2-6*x-2]);
  my(K = [x^2-79,x^2-x-80,x^2-x-117,x^2-142]);
  my(B = [x^2+1,x^2-x+1,x^2-x+17,x^2-x+18]);
  for(i=1,4,
    check(poldisc(F[i])==D[i] && poldisc(K[i])==D[i], "wrong D");
    check(poldisc(B[i])==[-4,-3,-67,-71][i], "wrong imaginary discriminant");
    cubic_point(i,F[i]);
    print("D=",D[i],"  cubic point verified");
    descent("F",F[i],1,8,1);
    descent("K",K[i],[6,3,3,3][i],[16,8,8,8][i],1);
    descent("B",B[i],[1,1,3,21][i],8,0)
  );
  print("All twelve descent bounds verified.")
}

iferr(verify_fields(), err, print(err); quit(1));
quit(0);
