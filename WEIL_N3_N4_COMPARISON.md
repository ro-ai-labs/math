# Non-Subfield Weil Descent: Conic $L((n+1)O)$ vs. Symmetrized Semaev ($n = 3, 4$)

**Date:** 2026-12-05  
**Script:** [weil_n3_n4_benchmark.py](weil_n3_n4_benchmark.py)  
**Raw Data:** [weil_n3_n4_results.json](weil_n3_n4_results.json)  
**Curves:** Genuine non-subfield curves $E(\mathbb{F}_{p^n}): y^2 = x^3 + z$ ($b = z \notin \mathbb{F}_{p^{n/d}}$, $p \equiv 1 \pmod 3$, no $z$-shift needed; factor base $x \in \mathbb{F}_p$).

---

## 1. $n = 3$: Conic $L(4O)$ (`6×6 deg-2`) vs. Symmetrized Semaev $S_4$ (`3×3 deg-4`)

All 6 primes from 21-bit to 90-bit $E(\mathbb{F}_{p^3})$ ran single-threaded (`msolve -t 1`), 100% independently verified ($P_1 + P_2 + P_3 = R$ on $E(\mathbb{F}_{p^3})$ with $x(P_i) \in \mathbb{F}_p$):

| Prime $p$ ($p \equiv 1 \bmod 3$) | Curve Size | Conic `msolve` (1t) | Conic Total | Semaev $S_4$ `msolve` (1t) | Semaev $S_4$ Total |
|---:|---:|---:|---:|---:|---:|
| 103 | ~21-bit | 4.79 ms | 6.00 ms | **3.28 ms** | **5.37 ms** |
| 1,009 | ~30-bit | 4.10 ms | **5.45 ms** | **3.03 ms** | 6.53 ms |
| 10,009 | ~40-bit | 4.39 ms | **5.73 ms** | **3.18 ms** | 7.06 ms |
| 100,003 | ~50-bit | 4.30 ms | **5.55 ms** | **3.23 ms** | 6.18 ms |
| 1,000,003 | ~60-bit | 4.34 ms | **5.84 ms** | **3.05 ms** | 6.28 ms |
| 1,000,000,009 | **~90-bit** | 4.60 ms | **6.23 ms** | **3.36 ms** | 10.64 ms |

- **Takeaway at $n=3$:** Both are completely $p$-invariant up to 90-bit curves. Symmetrized Semaev $S_4$ (`3×3 deg-4`) is ~1.3× faster inside `msolve`, while Conic $L(4O)$ (`6×6 deg-2`) is **faster end-to-end** (`6.23 ms` vs `10.64 ms` at 90-bit) because it recovers the exact signed ordinates $y_i = -a(x_i)/b_0$ directly without computing 3 extension-field square roots or searching 8 sign combinations.

---

## 2. $n = 4$: Conic $L(5O)$ (`12×12 deg-2`) on $E(\mathbb{F}_{p^4}): y^2 = x^3 + z$

Using $a(X) = a_2 X^2 + a_1 X + a_0$, $b(X) = X + b_0$, $a_0 = y_R(r + b_0) - a_2 r^2 - a_1 r$, and $N(X) = (X^3 + z)(X + b_0)^2 - a(X)^2 = (X - r)C(X)$, imposing $C(X) \in \mathbb{F}_p[X]$ yields **12 quadratic equations in 12 $\mathbb{F}_p$-variables** (Bézout bound $2^{12} = 4096$).

| Prime $p$ | Curve Size $\approx \log_2(p^4)$ | `msolve` 1t (30s cap) | `msolve` 8t | Verified |
|---:|---:|---:|---:|---|
| 103 | ~27-bit | >30 s (timeout) | **19.77 s** | True |
| 1,009 | ~40-bit | >30 s (timeout) | **21.33 s** | True |
| 100,003 | **~67-bit** | >30 s (timeout) | **25.38 s** | True |

- **Takeaway at $n=4$:** `msolve` (8 threads) solves the $12 \times 12$ quadratic Weil-descent system cleanly and nearly $p$-invariantly (**`19.8–25.4 s`**, 3/3 independently verified up to 67-bit $E(\mathbb{F}_{p^4})$), pinning down the exact scaling jump from $n=3$ (`4.5 ms`, 6 vars) to $n=4$ (`~20–25 s`, 12 vars, ~4,500× jump on 8 threads due to the $2^6 \to 2^{12}$ Bézout and 6→12 variable increase).
