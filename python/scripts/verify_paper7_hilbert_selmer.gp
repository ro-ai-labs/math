\\ Paper 07.  Two-descent and integral index for E_431 over the Hilbert class field.
\\ Run with gp -qf -s 64M python/scripts/verify_paper7_hilbert_selmer.gp
\\ Class number parity and the sextic descent are manuscript inputs.
\\ All field identities and local computations below use exact arithmetic.

check(ok, msg) = if (!ok, error(msg));

\\ Write L = Q(theta)[s], using y for theta and x for s, with s^2 = -431.
\\ Search for a root A + s B of f giving an automorphism r of order 21
\\ fixing s.  Verify that root and the entire cycle by substitution.
rotation(f, F, s, theta) = {
  my(factors = nffactor(F, f), q, a, b, roots, z, orbit);
  for (i = 1, matsize(factors)[1],
    q = factors[i, 1];
    if (poldegree(q) != 2, next);
    a = -polcoef(q, 1) / 2;
    roots = nfroots(F, x^2 + poldisc(q) / (4*431));
    if (!#roots, next);
    b = roots[1];
    check(subst(f, x, a + s*b) == 0, "image of theta");
    z = theta + 0*s;
    orbit = vector(21);
    for (j = 1, 21,
      orbit[j] = z;
      z = subst(lift(a), y, z) + s*subst(lift(b), y, z);
      if (z == theta, break);
    );
    if (z == theta && #Set(orbit) == 21 && orbit[21] != 0 &&
        norm(norm(orbit[1] - orbit[4])) == 431,
      \\ Fix the numbering independently of the order of factors and roots.
      for (k = 1, 20,
        if (gcd(k,21) == 1 && polcoef(lift(polcoef(lift(orbit[k+1]),1)),0)
            == -888502049010/19310139155359,
          return(vector(21,j,orbit[1 + k*(j-1)%21]))
        );
      );
      error("rotation label")
    );
  );
  error("no rotation of order 21");
}

checkfield(f, F) = {
  my(fac = factor(Mod(f, 431)));
  check(F.disc == 431^10, "field discriminant");
  check(valuation(poldisc(f), 431) == 10, "index at 431");
  check(vecsort(Vec(fac[, 2])) == concat([1], vector(10, i, 2)), "ramification");
  check(vecmax([poldegree(g) | g <- fac[, 1]]) == 1, "residue degrees");
  check(F.sign == [1, 10], "signature");
  print("Degree 21, discriminant 431^10, one simple and ten double roots at 431.");
}

\\ One dyadic embedding, with s = 1 mod 8.  H is a degree-seven factor
\\ modulo 8, coprime to its cofactor modulo 2.  For theta_j = A + s B
\\ we evaluate 2(A+B) modulo 8, then divide by two to work modulo 4.
dyadic(f, orbit) = {
  my(H = x^7 + 5*x^6 + 2*x^3 + 6*x^2 + 6*x + 1);
  my(tau = Mod(Mod(1, 8)*x, H), a, b, u, z = vector(21));
  check(Mod(f % H, 8) == 0 && polisirreducible(Mod(H, 2)), "dyadic factor");
  check(gcd(Mod(H, 2), Mod(deriv(f), 2)) == 1, "dyadic Hensel condition");
  check((-431) % 16 == 1, "dyadic square root of -431");
  for (j = 1, 21,
    a = lift(polcoef(lift(orbit[j]), 0));
    b = lift(polcoef(lift(orbit[j]), 1));
    check(denominator(2*a, 1)%2 && denominator(2*b, 1)%2, "dyadic denominators");
    u = liftall(subst(2*(a+b), y, tau))/2;
    check(denominator(u, 1) == 1, "dyadic integrality");
    z[j] = Mod(Mod(u, 4), H);
    check(subst(f, x, z[j]) == 0, "dyadic root");
  );
  return(z);
}

\\ At one place over 431, theta = 143630 mod 431^2 is a simple root.
\\ Work modulo s^2, so the pair of coefficients of 1, s gives either
\\ the residue of a unit or the leading coefficient of a uniformizer.
ramified(f, orbit) = {
  my(p = 431, m = 143630, a, b, u, z = vector(21));
  check(subst(f, x, m) % (p^2) == 0 && subst(deriv(f), x, m) % p, "simple root");
  for (j = 1, 21,
    a = lift(polcoef(lift(orbit[j]), 0));
    b = lift(polcoef(lift(orbit[j]), 1));
    check(denominator(p*a, 1)%p && denominator(p*b, 1)%p, "431 denominators");
    u = subst(a + x*b, y, m);
    check(denominator(u, 1)%p, "431 integrality");
    z[j] = Mod(Mod(u, p), x^2);
    check(subst(f, x, z[j]) == 0, "431 root");
  );
  return(z);
}

\\ The action r^k c^eps on indices is j -> k + sign*j, sign = (-1)^eps.
transport(z, k, sign) = vector(21, j, z[1 + (k + sign*(j-1)) % 21]);

\\ The products u_j u_{j+3} are killed by the C7 norm on squareclasses.
relativebasis(z) = {
  my(d = vector(21, j, z[j] - z[1 + (j+2)%21]));
  return(concat(vector(18, j, z[j]*z[j+3]), vector(18, j, d[j]*d[j+3])));
}

dyadicbits(u) = {
  my(v = liftall(u^127 - 1)/2);
  check(denominator(v, 1) == 1, "dyadic unit");
  return(Vecrev(v, 7)~);
}

ramifiedbits(u) = {
  my(v = (polcoef(lift(u), 0) == 0), a = lift(polcoef(lift(u), v)));
  check(a != 0, "valuation at 431 exceeds one");
  return([v, kronecker(a, 431) == -1]~);
}

\\ The third coordinate is the sum of the first two over F_2.
coordinate(M, i) = concat(if (i == 1, 0*M, M), if (i == 0, 0*M, M));
rank2(M) = matrank(Mod(M, 2));
ranks(A, B) = [rank2(A), rank2(B), rank2(matconcat([A; B]))];

\\ Emit the rows as nonnegative integers for a separate certificate check.
packed431(M) = lift(Mod(M,2))*vector(matsize(M)[2],j,2^(j-1))~;

descent(t, Y, P) = {
  my(R2 = matrix(0, 36), Rp = matrix(0, 36));
  my(M2 = matrix(0, 72), Mp = matrix(0, 72));
  my(z, labels, i, R, V, U, rs, ms);
  forstep (sign = -1, 1, 2,
    for (k = 0, 2,
      z = transport(Y, k, sign);
      labels = vector(3, j, liftall(subst(t, y, z[j])));
      check(Set(labels) == [0, 1, 3], "dyadic t labels");
      i = select(j -> labels[j+1] == 0, [0, 1, 2])[1];
      R = Mat([dyadicbits(u) | u <- relativebasis(z)]);
      R2 = matconcat([R2; R]);
      M2 = matconcat([M2; coordinate(R, i)]);
    );
  );
  for (k = 0, 20,
    z = transport(P, k, 1);
    labels = vector(3, j, lift(polcoef(lift(subst(t, y, z[j])), 0)));
    check(vecsort(labels) == [24, 419, 419], "431 t labels");
    i = select(j -> labels[j+1] == 24, [0, 1, 2])[1];
    R = Mat([ramifiedbits(u) | u <- relativebasis(z)]);
    V = Mat(R[1, ]); U = Mat(R[2, ]);
    Rp = matconcat([Rp; R]);
    Mp = matconcat([Mp; coordinate(V, i); coordinate(U, i) + coordinate(V, (i+1)%3)]);
  );
  rs = ranks(R2, Rp); ms = ranks(M2, Mp);
  print("Restriction ranks at 2, at 431, together = ", rs);
  print("Equation ranks at 2, at 431, together = ", ms);
  check(rs == [30, 30, 36], "independence of relative basis");
  check(ms == [36, 36, 54], "local conditions");
  if (getenv("PAPER7_BINARY_ROWS") == "1",
    print("Restrictions ", Vec(packed431(matconcat([R2; Rp]))));
    print("Equations ", Vec(packed431(matconcat([M2; Mp]))));
  );
  print("Relative kernel dimension = ", 2*rs[3] - ms[3]);
  print("Including the sextic dimension 5 gives ", 2*rs[3] - ms[3] + 5);
}


\\ Work over F_21 and use the exact images of theta in L. The abscissa
\\ polynomial is certified in verify_paper7_hilbert_heights.py.
fixed431(u) = {
  my(v = subst(lift(u, x), x, 0));
  check(v == u, "point outside the reflection field");
  return(v);
}

\\ Apply an integral group ring element to a point over the reflection field.
act431(E, z, g, P) = {
  my(R = [0]);
  for (j = 0, 20,
    my(n = polcoef(g,j));
    if (n, R = elladd(E,R,ellmul(E,subst(lift(P),y,z[j+1]),n)));
  );
  return(fixed431(R));
}

generator431(E, z, Q, R, A) = {
  my(r = Mod(u,u^21-1), d = r+1/r-1, h = r*(r+1)*sum(j=0,6,(-r^3)^j));
  my(U = [1,0], H, G, delta);
  check(d*h == 2, "integral orbit identity");
  if (act431(E,z,sum(i=0,20,u^i),Q) != ellmul(E,U,2), U = ellneg(E,U));
  H = elladd(E,act431(E,z,lift(d),A),ellsub(E,U,R));
  check(ellmul(E,H,2) == act431(E,z,lift(d),Q), "symmetric half");
  delta = ellsub(E,Q,act431(E,z,lift(h),H));
  check(ellmul(E,delta,2) == [0], "torsion correction");
  G = elladd(E,H,delta);
  check(act431(E,z,lift(h),G) == Q, "integral orbit generator");
  check(act431(E,z,sum(i=0,20,u^i),G) == U, "trace of generator");
  fordiv (21, m,
    check(abs(polresultant(u^m-1,u^2-u+1)) == if(m%3,1,4), "orbit determinant");
  );
  print("Integral orbit identity and generator trace verified.");
}

points431(F, z, E) = {
  my(g = Polrev([-69277, -416246, -1624514, -152795, 1178277, 2762460,
      -676949, -1320482, -1291791, 1240342, 534623, 134350, -427868,
      48661, 48254, 56130, -9198, 5393, -1299, 633, 374, 49]));
  my(ab, a, Q, R = [0], B, A, V, W);
  check(polisirreducible(g), "abscissa polynomial");
  ab = nfroots(F, g);
  check(#ab == 1, "unique abscissa over F_21");
  a = ab[1];
  Q = [a, nfroots(F, x^2+x*a-a^3+1)[1]];
  check(ellisoncurve(E, Q) && subst(g, x, a) == 0, "Heegner point");
  forstep (i = 1, 21, 3,
    R = elladd(E, R, subst(lift(Q), y, z[i]));
  );
  R = fixed431(R);
  check(subst(4*x^3-3*x^2-4*x-13, x, R[1]) == 0, "cubic trace");
  B = ellsub(E, Q, R);
  ab = nfroots(F, x^4+8*x+1 - B[1]*(4*x^3+x^2-4));
  check(#ab == 2, "two halves in the reflection field");
  a = ab[1];
  A = [a, nfroots(F, x^2+x*a-a^3+1)[1]];
  if (ellmul(E, A, 2) != B, A = ellneg(E, A));
  check(ellisoncurve(E, A) && ellmul(E, A, 2) == B, "half of Q - R");
  generator431(E, z, Q, R, A);
  V = vector(21, i, subst(lift(A), y, z[i]));
  W = vector(11, i, if(i == 1, A, fixed431(elladd(E, V[i], V[23-i]))));
  print("Degree 21 abscissa, cubic trace and 2A = Q - R verified.");
  return(liftall(W));
}

\\ Express g(r+r^-1)(2-r^3-r^-3) in the basis 1, r^i+r^-i.
coeffs431(g) = {
  my(z = Mod(u, u^21-1), h = lift((2-z^3-z^-3)*subst(g, x, z+z^-1)));
  for (i = 1, 10, check(polcoef(h,i) == polcoef(h,21-i), "reflection symmetry"));
  return(vector(11, i, lift(polcoef(h, i-1))));
}

tests431(l, fs) = {
  my(v = List(), D = Mod(1,l)*fs[1]*fs[2]);
  for (i = 1, 2,
    my(bound = if(i == 1, 170, 22000), fac = factormod(fs[i],l)[,1]);
    for (j = 1, #fac,
      if (l <= 3 || l^poldegree(fac[j]) <= bound,
        my(g = D \ fac[j]);
        check(g*fac[j] == D, "polynomial quotient");
        listput(v, coeffs431(g));
      );
    );
  );
  return(Set(Vec(v)));
}

\\ Keep only combinations whose reductions have not yet disproved
\\ divisibility modulo torsion. N/l is even also when l = 2.
remaining431(q, l, N, f, W, tests) = {
  my(roots = polrootsmod(f, q), M, B, left = List());
  my(Eq = ellinit([1,0,0,0,-1], q));
  check(#roots == 1 && N%(2*l) == 0, "residue field and cofactor");
  M = subst(W, y, roots[1]);
  for (i = 1, 11, check(ellisoncurve(Eq, M[i]), "reduced reflection sum"));
  B = vector(11, i, ellmul(Eq, M[i], N/l));
  for (j = 1, #tests,
    my(P = [0]);
    for (i = 1, 11,
      if (tests[j][i], P = elladd(Eq, P, ellmul(Eq, B[i], tests[j][i])));
    );
    if (P == [0], listput(left, tests[j]));
  );
  return(Vec(left));
}

saturate431(f, F, z) = {
  my(E = ellinit([1,0,0,0,-1]), W = points431(F, z, E));
  my(den = denominator(W,1)*poldisc(f), pending = Map(), count = 0);
  my(fs = [x^3+x^2-2*x-1, x^6-x^5-6*x^4+6*x^3+8*x^2-8*x+1]);
  for (i = 1, 2,
    check(x^poldegree(fs[i])*subst(fs[i], x, x+1/x) == polcyclo(7*3^(i-1)),
          "real cyclotomic polynomial");
  );
  forprime (l = 2, 22000,
    if (l == 7, next);
    my(v = tests431(l, fs));
    if (#v, mapput(pending, l, v); count += #v);
  );
  check(count == 2477 && #pending == 413, "candidate list");
  print(count, " tests at ", #pending, " primes.");
  forprime (q = 5, 4000000,
    if (den%q == 0 || kronecker(-431, q) != -1, next);
    my(N = q+1-ellap(E,q), primes = factor(N/2)[,1]);
    for (j = 1, #primes,
      my(l = primes[j], v);
      if (!mapisdefined(pending, l, &v), next);
      my(left = remaining431(q, l, N, f, W, v));
      if (#left, mapput(pending, l, left), mapdelete(pending, l));
    );
    if (#pending == 0,
      print("All combinations excluded through auxiliary prime ", q, ".");
      return(1);
    );
  );
  error("remaining saturation primes ", Vec(pending));
}

verify_hilbert_selmer() = {
  \\ The polynomial from the paper, originally obtained with polclass(-431, 1).
  my(f = Pol([1, -3, 6, -9, 9, 4, -10, 36, -30, 14, -2, -66, 41,
              -83, 44, -10, 21, 40, 16, 15, 12, 1]));
  my(F, theta, s = Mod(x, x^2 + 431), z, t);
  check(poldegree(f) == 21 && polisirreducible(f), "degree or irreducibility");
  F = nfinit(subst(f, x, y));
  checkfield(f, F);
  theta = Mod(y, F.pol);
  z = rotation(f, F, s, theta);
  check(norm(theta) == -1, "unit norm");
  \\ Every possible generator replaces shift 3 by one of +/-3, +/-6, +/-9.
  for (j = 1, 3,
    check(norm(norm(z[1] - z[1 + 3*j])) == 431, "difference norm");
  );
  print("Rotation order 21, norms of theta and theta - r^3(theta) = -1, 431.");
  t = nfisincl(y^3 - y - 8, F)[1];
  check(subst(y^3 - y - 8, y, subst(t, y, theta)) == 0, "cubic generator");
  check(denominator(t, 1)%2 && denominator(t, 1)%431, "cubic denominators");
  descent(t, dyadic(f, z), ramified(f, z));
  saturate431(f, F, z);
  print("Paper 07 Hilbert descent and index verified.");
}

iferr(verify_hilbert_selmer(), e, print(e); quit(1));
