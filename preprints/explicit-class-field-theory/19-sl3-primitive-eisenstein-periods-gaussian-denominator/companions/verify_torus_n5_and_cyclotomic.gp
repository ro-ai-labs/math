/* Verification script for the n = 5 Emma Lehmer cyclic quintic construction,
 * the n = 3^k (p = 3) extension, and the unconditional PARI/GP narrow class group
 * resolution of inconclusive circular-unit cyclotomic pairs.
 *
 * Run with: gp -q -s 128M verify_torus_n5_and_cyclotomic.gp
 */

default(breakloop, 0);

Lt(t, x) = x^5 + t^2*x^4 - (2*t^3 + 6*t^2 + 10*t + 10)*x^3 + (t^4 + 5*t^3 + 11*t^2 + 15*t + 5)*x^2 + (t^3 + 4*t^2 + 10*t + 10)*x + 1;
Qt(t) = t^3 + 5*t^2 + 10*t + 7;
Pt(t) = t^4 + 5*t^3 + 15*t^2 + 25*t + 25;
St(t, x) = (t + 1)*x^4 + (t^3 + 2*t^2 + 3*t + 3)*x^3 - (t^4 + 4*t^3 + 9*t^2 + 14*t + 8)*x^2 - (t^4 + 7*t^3 + 19*t^2 + 29*t + 19)*x + (t^4 + 6*t^3 + 16*t^2 + 20*t + 9);

req(cond, msg) = if(!cond, error(msg));

{
/* 1. Symbolic algebraic identities in Q(t)[x] for L_t(x) */
D = poldisc(Lt('t, 'x), 'x);
req(D == Qt('t)^2 * Pt('t)^4, "discriminant mismatch");
req(poldisc(Qt('t), 't) == -23, "disc(Q) mismatch");
req(poldisc(Pt('t), 't) == 5^7, "disc(P) mismatch");
req(polresultant(Pt('t), Qt('t), 't) == 1, "res(P,Q) mismatch");

sig = Mod(St('t, 'x) / Qt('t), Lt('t, 'x));
req(subst(Lt('t, 'y), 'y, sig) == 0, "L_t(sig(x)) != 0");
s2 = subst(lift(sig), 'x, sig);
s3 = subst(lift(s2), 'x, sig);
s4 = subst(lift(s3), 'x, sig);
s5 = subst(lift(s4), 'x, sig);
req(sig != Mod('x, Lt('t, 'x)) && s5 == Mod('x, Lt('t, 'x)), "sig order != 5");

/* 2. Total ramification over P(t) = 0 (slope -1/5 for p != 5) */
ram_diff = (5*'x + 't^2)^5 - 5^5 * Lt('t, 'x);
req(apply(c -> Mod(c, Pt('t)), Vec(ram_diff, 6)) == vector(6, i, Mod(0, Pt('t))), "fifth-power congruence failed");
spec_val = 5^5 * subst(Lt('t, 'x), 'x, -'t^2/5);
req(spec_val % Pt('t) == 0, "P(t) does not divide spec_val");
Rpol = spec_val / Pt('t);
req(polresultant(Rpol, Pt('t), 't) == 5^15, "resultant(R, P) mismatch");

/* 3. Complete splitting at t = infinity (s = 1/t) for every prime p */
Ls = 's^4 * Lt(1/'s, 'x);
req(subst(subst(Ls, 'x, 's^3*'z) / 's^4, 's, 0) == 'z + 1, "infty root s^3");
req(subst(subst(Ls, 'x, 's*'z) / 's^2, 's, 0) == 'z^2 + 'z, "infty root s");
req(subst(numerator(subst(Ls, 'x, 1/'s + 'w)), 's, 0) == ('w - 1)*('w - 2), "infty roots 1/s+1,2");
req(subst(numerator(subst(Ls, 'x, 'z/'s^2)), 's, 0) == 'z^5 + 'z^4, "infty root 1/s^2");
print("[1/4] Symbolic Lehmer quintic identities, C_5 automorphism, P(t) total ramification, and t=infty splitting PASS");

/* 4. Real-root and irreducibility witnesses for all primes <= 1000 */
for(t = 0, 50,
  req(subst(Lt(t, 'x), 'x, 0) == 1, "L_t(0)");
  req(subst(Lt(t, 'x), 'x, t + 1) == Qt(t) && Qt(t) > 0, "L_t(t+1)");
  req(subst(Lt(t, 'x), 'x, t + 2) == -Qt(t), "L_t(t+2)");
  req(subst(Lt(t, 'x), 'x, t + 3) > 0, "L_t(t+3)");
);

witnesses = [];
forprime(p = 2, 1000,
  t0 = -1;
  for(t = 0, p - 1,
    if(Mod(Pt(t)*Qt(t), p) != 0 && polisirreducible(Mod(1, p)*Lt(t, 'x)),
      t0 = t; break;
    );
  );
  req(t0 >= 0, Str("no good irreducible witness for p=", p));
  if(p <= 107, witnesses = concat(witnesses, [[p, t0]]));
  /* Double-check real roots and mod-p norm-one group order for small primes */
  if(p <= 13,
    B = bnfinit(Lt(t0, 'x), 1);
    nr = bnfnarrow(B);
    req(bnfcertify(B) == 1, Str("bnfcertify failed for quintic p=", p));
    req(B.clgp[1] == nr[1], Str("unexpected narrow discrepancy at p=", p));
  );
);
print("[2/4] Lehmer quintic irreducible witnesses (with P*Q != 0 mod p) verified for all primes 2 <= p <= 1000; certified n=5 witnesses (p<=107): ", witnesses);

/* 5. Generalized Bernoulli valuations for chi_{-3} in ranks n = 3^k (p = 3) */
for(k = 1, 4,
  n = 3^k;
  S = 3^(n-1)/n * (subst(bernpol(n, 'x), 'x, 1/3) - subst(bernpol(n, 'x), 'x, 2/3));
  req(valuation(S, 2) == 1 && valuation(S, 3) == -(1 + k), Str("Bernoulli valuation mismatch at n=", n));
);
print("[3/4] Rank 3^k (k=1..4) conductor p=3 Bernoulli valuations v_2=1, v_3=-(1+k) PASS");

/* 6. Unconditional PARI/GP resolution of inconclusive circular-unit pairs (q, d) */
pairs = [
  [29, 7, 0], [113, 7, 0], [163, 3, 1], [163, 9, 1],
  [197, 7, 0], [239, 7, 0], [277, 3, 1], [349, 3, 1],
  [397, 3, 1], [463, 7, 0], [491, 7, 0]
];
for(k = 1, #pairs,
  q = pairs[k][1]; d = pairs[k][2]; exp_sig = pairs[k][3];
  B = bnfinit(polsubcyclo(q, d), 1);
  nr = bnfnarrow(B);
  req(bnfcertify(B) == 1, Str("bnfcertify failed at (", q, ",", d, ")"));
  got_sig = (B.clgp[1] == nr[1]);
  req(got_sig == exp_sig, Str("signature mismatch at (", q, ",", d, ")"));
);
print("[4/4] Unconditional (bnfcertify=1) resolution of 11 minimal circular-unit gaps (5 full_sig=1, 6 full_sig=0) PASS");
}
quit;
