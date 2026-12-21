\\ Independent PARI/GP verification of Paper 14.
\\ Run: gp -fq -s 512M verify_hecke_pari.gp

\p 55

\\ --- Step 1: Cubic field D=-31 and complex/real embeddings ---
bnf = bnfinit(x^3 + x - 1);
if(bnf.disc != -31 || bnf.clgp.no != 1, error("K arithmetic failed"));
r0 = real(select(z -> abs(imag(z)) < 1e-40, polroots(x^3 + x - 1))[1]);
t_c = select(z -> imag(z) > 0.1, polroots(x^3 + x - 1))[1];
d_c = sqrt(-2 - t_c);
if(abs((t_c + t_c^2 + d_c)/2) < 1, d_c = -d_c);
u_c = (t_c + t_c^2 + d_c)/2;

H_pol = x^6 + 2*x^5 + 2*x^4 + x^3 + 2*x^2 + 2*x + 1;
bnfH = bnfinit(H_pol);
if(abs(bnfH.disc) != 31^2 * 11 || bnfH.clgp.no != 1, error("H arithmetic failed"));

q_id = idealhnf(bnf, 2 + x);
bnr1 = bnrinit(bnf, [q_id, [1]], 1);
if(bnr1.clgp.cyc != [2], error("Cl_{q*inf} order != 2"));

L0 = lfun([bnr1, [1]], 0, 1);
err0 = abs(L0 - 2 * log(abs(u_c)));
printf("R=1   (deg   6): L'(0, chi) vs 2*log|u|    err = %.3e\n", err0);
if(err0 > 1e-40, error("R=1 L-derivative mismatch"));

\\ --- Step 2: Decompress (T_27, b_27) and check exact Pell + norms ---
g_poly(m) = {
  my(g = 'W, k = 1);
  if(m == 1, return('W + 1));
  while(k < m, g = g^3 - 3*g; k *= 3);
  g + 1;
}
g3 = g_poly(3); g9 = g_poly(9); g27 = g_poly(27);

{
T3_vec = [20, -13, -22, -1, 0, 3, -7, 5, 7];
b3_vec = [4, -19, 17, 0, 2, -3, -2, 7, -6];
T9_vec = [6023262, -14723732, 8641315, 56964976, -139212523, 81670842,
  26463893, -64364364, 37488811, -165053734, 403414051, -236713251,
  -76120331, 185095330, -107771627, 117180047, -286254749, 167835804,
  55662884, -135472011, 78985635, -22291643, 54434573, -31897544,
  -10815176, 26338346, -15370817];
b9_vec = [6718531, -6763113, -4518905, 64370016, -64813585, -43271375,
  36806194, -37194762, -24544407, -185360493, 186615352, 124637536,
  -106794806, 107936928, 71195197, 134937097, -135916298, -90636245,
  75381903, -76145380, -50316236, -26135687, 26334286, 17542045,
  -14279215, 14417845, 9539933];

ROWS_27 = [
  [-1898304, 399650, -1525596, -2557718, 4278754, -1002694],
  [481802, 2929158, -2010264, 87138, 1247718, -1860358],
  [-1140528, 111285, -460384, -342770, 1660163, -484689],
  [-442462, 1087226, -302897, 167931, 369739, -792019],
  [1266206, -1339743, 2550308, 1896740, -1828091, -663163],
  [-780934, -3062568, 2552925, 267753, -1224767, 1391917],
  [1174969, -230611, 2322142, 923897, -1747064, 732825],
  [741813, -977292, -2275205, 597038, -611840, 380585],
  [599459, 939217, -2941176, -1445717, 2263722, -42171],
  [1011001, 2244315, -2138951, -288352, 499871, 186070],
  [-553664, -87007, -1754852, -1596174, 1543925, 957913],
  [1006677, -22096, 2048062, -730807, -21493, 193470],
  [-101443, -1591685, 1162948, 359821, -1530430, 778929],
  [-1517277, -843407, 2642763, 1366040, -2623163, 409706],
  [-424313, 629727, 2061156, 1603387, -2369820, -767731],
  [-973933, -515446, -1985467, -382500, 412030, -56965],
  [1432919, 1204390, -1655879, -1127348, 1122152, -757287],
  [823396, -563058, -1366282, -2147774, 2672554, -84388],
  [279041, 814235, -2380480, -681737, 532190, 324051],
  [1694075, -12904, 340721, -123774, -202732, -411865],
  [-591175, -1379281, 124500, 1305583, -2022910, 1382799],
  [656143, 251345, 1312156, 1395927, -3198302, 1442493],
  [1570438, -3592043, 2140571, 734625, -1764802, 1164920],
  [1919973, -2678956, -906707, -866818, 1154990, 706849],
  [2558790, 853864, -1967797, -667409, 714575, -330437],
  [816702, -1527568, -2099874, -1092124, 2606270, 71034],
  [1488599, 1235217, -2248997, -68770, 212409, -540876]
];
H_EXP = [-27, -23, 0, -25, -16, -1, -21, -15, 10, -17, -18, 2, -23,
         -21, 9, -24, -17, 0, -27, -18, 5, -24, -19, 2, -25, -26];

C_tab = vector(81);
C_tab[1] = Mod(2, g27);
C_tab[2] = Mod('W, g27);
for(j = 3, 81, C_tab[j] = C_tab[j-1]*C_tab[2] - C_tab[j-2]);

inv_fac = Mod(1, g27);
for(k = 1, 26,
  my(idx = lift(Mod(2, 81)^(k-2)));
  my(z = C_tab[idx + 1]);
  my(hk = H_EXP[k]);
  inv_fac *= z^(-hk);
);
f_polys = vector(6, l,
  my(s = Mod(ROWS_27[1][l], g27) + sum(s=1, 26, ROWS_27[s+1][l] * C_tab[s+1]));
  lift(s * inv_fac)
);
}

tri_to_E(vec, m, gm) = vector(3, t, Mod(sum(j=0, m-1, vec[3*j + t] * 'W^j), gm));
E_add(A, B) = vector(3, i, A[i] + B[i]);
E_mul(A, B, gm) = {
  my(p0 = A[1]*B[1], p1 = A[1]*B[2] + A[2]*B[1],
     p2 = A[1]*B[3] + A[2]*B[2] + A[3]*B[1],
     p3 = A[2]*B[3] + A[3]*B[2], p4 = A[3]*B[3]);
  [p0 + p3, p1 - p3 + p4, p2 - p4];
}

T27_E = vector(3, t, Mod(f_polys[t], g27));
b27_E = vector(3, t, Mod(f_polys[t+3], g27));
T9_E = tri_to_E(T9_vec, 9, g9);
b9_E = tri_to_E(b9_vec, 9, g9);
T3_E = tri_to_E(T3_vec, 3, g3);
b3_E = tri_to_E(b3_vec, 3, g3);

check_pell(T_E, b_E, gm, label) = {
  my(D = [Mod(2, gm), Mod(1, gm), Mod(0, gm)],
     lhs = E_add(E_mul(T_E, T_E, gm), E_mul(D, E_mul(b_E, b_E, gm), gm)));
  if(lhs != [Mod(4, gm), Mod(0, gm), Mod(0, gm)], error(concat("Pell failed at ", label)));
}
check_pell(T3_E, b3_E, g3, "m=3");
check_pell(T9_E, b9_E, g9, "m=9");
check_pell(T27_E, b27_E, g27, "m=27");

sub_W(A, wsub, gm) = vector(3, t, Mod(subst(lift(A[t]), 'W, wsub), gm));
H_mul(P, Q, gm) = {
  my(D = [Mod(-2, gm), Mod(-1, gm), Mod(0, gm)]);
  [E_add(E_mul(P[1], Q[1], gm), E_mul(D, E_mul(P[2], Q[2], gm), gm)),
   E_add(E_mul(P[1], Q[2], gm), E_mul(P[2], Q[1], gm))];
}
sig = 'W^2 - 2; sig9 = Mod(sig, g27);
for(step=1, 8, sig9 = Mod(subst(lift(sig9), 'W, sig), g27));
sig9 = lift(sig9);
sig18 = lift(Mod(subst(sig9, 'W, sig9), g27));
V3_num = [T27_E, b27_E];
V3_s9 = [sub_W(T27_E, sig9, g27), sub_W(b27_E, sig9, g27)];
V3_s18 = [sub_W(T27_E, sig18, g27), sub_W(b27_E, sig18, g27)];
N32 = H_mul(V3_num, H_mul(V3_s9, V3_s18, g27), g27);
V2_lift = [sub_W(T9_E, 'W^3 - 3*'W, g27), sub_W(b9_E, 'W^3 - 3*'W, g27)];
if(N32 != [vector(3, t, 4*V2_lift[1][t]), vector(3, t, 4*V2_lift[2][t])], error("Norm N(V_3)=V_2 failed"));
print("Algebraic decompression, Pell identities (m=3,9,27), and N(V_3)=V_2: EXACT PASS");

\\ --- Step 3: Evaluate 4*log|sigma^j V_n| vs PARI lfun inverse Fourier transforms ---
eval_logs(T_E, b_E, m) = {
  localprec(130);
  my(t_hi = select(z -> imag(z) > 0.1, polroots(x^3 + x - 1))[1],
     d_hi = sqrt(-2 - t_hi));
  if(abs((t_hi + t_hi^2 + d_hi)/2) < 1, d_hi = -d_hi);
  my(t2 = t_hi^2);
  vector(m, j,
    my(w = 2*cos(2*Pi*lift(Mod(2, 3*m)^(j-1))/(3*m)),
       Tv = sum(t=1, 3, subst(lift(T_E[t]), 'W, w) * [1, t_hi, t2][t]),
       bv = sum(t=1, 3, subst(lift(b_E[t]), 'W, w) * [1, t_hi, t2][t]),
       Vj = (Tv + bv*d_hi)/2);
    4 * log(abs(Vj))
  );
}

dl(n, R, m) = { my(p = 1); n = n % R; for(j=0, m-1, if(p == n || (R - p) % R == n, return(j)); p = (2*p) % R); error("dl fail"); }
mkchar(bnr, R, m, k) = {
  my(cyc = bnr.clgp.cyc, gens = bnr.gen);
  vector(#cyc, r,
    my(d = cyc[r], g = gens[r], c = bnrisprincipal(bnr1, g, 0)[1], nm = idealnorm(bnf, g), jg = dl(nm, R, m));
    (d * c / 2 + (d / m) * k * jg) % d
  );
}

bnr9  = bnrinit(bnf, [9  * q_id, [1]], 1);
bnr27 = bnrinit(bnf, [27 * q_id, [1]], 1);
bnr81 = bnrinit(bnf, [81 * q_id, [1]], 1);

D3 = vector(27);
D3[1] = 4 * L0;
t0 = getwalltime();
{
for(k = 1, 13,
  my(val);
  if(k % 9 == 0,
    val = lfun([bnr9, mkchar(bnr9, 9, 3, k/9)], 0, 1),
  if(k % 3 == 0,
    val = lfun([bnr27, mkchar(bnr27, 27, 9, k/3)], 0, 1),
    val = lfun([bnr81, mkchar(bnr81, 81, 27, k)], 0, 1)
  ));
  D3[k + 1] = val;
  D3[27 - k + 1] = conj(val);
);
}
elapsed = getwalltime() - t0;

D1 = vector(3, k, D3[9*(k-1) + 1]);
D2 = vector(9, k, D3[3*(k-1) + 1]);

check_layer(T_E, b_E, m, Dvec, Rval) = {
  my(obs = eval_logs(T_E, b_E, m),
     ran = vector(m, j, real(sum(k=0, m-1, Dvec[k+1] * exp(-2*Pi*I*(j-1)*k/m))) / m),
     maxe = 0.0);
  for(j=1, m, maxe = max(maxe, abs(obs[j] - ran[j])));
  printf("R=%-2d  (deg %3d): max_j |log|sigma^j A|^2 - r^{an}_j| = %.3e\n", Rval, 6*m, maxe);
  if(maxe > 1e-35, error(concat("Layer mismatch at R=", Str(Rval))));
}

check_layer(T3_E, b3_E, 3, D1, 9);
check_layer(T9_E, b9_E, 9, D2, 27);
check_layer(T27_E, b27_E, 27, D3, 81);
printf("PARI/GP PASS: all 14 L-functions and 39 conjugates verified in %.2fs.\n", elapsed / 1000.0);
quit;
