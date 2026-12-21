"""Reproduce the prime class number census and the three zeros at level 453."""

from itertools import product

from flint import fmpz_poly
from sympy import Matrix, Poly, QQ, factorint, isprime, primerange, symbols

from ecdlp_barriers.fricke_rank import reduced_forms
from ecdlp_barriers.fricke_simultaneous import _hecke, _moments, simultaneous


def verify_exception(record):
    """Apply the three cubic spectral projectors in Q[x]/(x^3+x^2-2x-1)."""
    x = symbols("x")
    g = Poly(x**3+x**2-2*x-1, x, domain=QQ)
    cp = g*Poly(x**5+3*x**4-6*x**3-18*x**2+8*x+19, x, domain=QQ)
    if cp.discriminant() != 5*7**2*29**2*238001:
        raise ArithmeticError("Incorrect discriminant in the sharp row bound")
    if record["q"] != 2 or record["polynomial"] != fmpz_poly(
            [int(cp.nth(k)) for k in range(9)]):
        raise ArithmeticError("Unexpected level-453 polynomial")

    # The first coefficient of T_2^j only uses terms through 2^j.
    traces = []
    for row in _moments(151, 3, 7, (3,), (1,), 2, 2, 128):
        r = []
        for j in range(8):
            r.append(row[1])
            if j < 7:
                row = [0]+_hecke(row, 2, (len(row)-1)//2)
        traces.append(r)
    # Tr(x^k) for k=0,...,4 via Newton's identities for g.
    power = (3, -1, 5, -4, 13)
    gram = Matrix(3, 3, lambda i, j: power[i+j])
    moments = gram.inv()*Matrix(traces)

    for alpha, value in ((x, 96+4*x-12*x**2), (x**2-2, 0), (1-x-x**2, 19-4*x-x**2)):
        a = Poly(alpha, x, domain=QQ)
        slope = cp.diff().compose(a).rem(g)
        if not g.compose(a).rem(g).is_zero or slope.is_zero:
            raise ArithmeticError("Invalid cubic root")
        # Synthetic division of cp(T) by T-alpha, then take the
        # first coefficient of this polynomial in T_2 on S_eta(h_rho).
        z = total = Poly(0, x, domain=QQ)
        for k in reversed(range(8)):
            z = (z*a+cp.nth(k+1)).rem(g)
            total += z*Poly(sum(moments[j, k]*x**j for j in range(3)), x, domain=QQ)
        if not (29*total - slope*Poly(value, x, domain=QQ)).rem(g).is_zero:
            raise ArithmeticError("Incorrect normalized central value")


def main():
    records = []
    extra = {131: 3, 151: 2, 179: 3, 227: 3, 251: 3}
    for p in primerange(7, 300):
        if p % 4 != 3:
            continue
        h = len(list(reduced_forms(p)))
        if h < 5 or not isprime(h):
            continue
        inert = next(t for t in primerange(2, p) if pow(t, (p-1)//2, p) == p-1)
        for M in ([1, inert, 15] if p in (103, 127) else [1, inert]):
            for signs in product((-1, 1), repeat=len(factorint(M))):
                rec = simultaneous(p, M, signs, extra.get(p))
                if not rec["simple"] or "support" not in rec:
                    raise ArithmeticError(f"Incomplete certificate at {(p,M,signs)}")
                print(p, M, signs, "active", rec["dim"], "simple", rec["simple"],
                      "by orbit", rec["lower"], "per column", rec["support"], flush=True)
                records.append(rec)

    ranks = {(r["p"], r["M"], r["signs"]): (r["dim"], r["split"], r["trace_rank"])
             for r in records if "trace_rank" in r}
    if ranks != {(131, 2, (-1,)): (4, 3, 8), (151, 3, (1,)): (8, 2, 21),
                 (179, 2, (-1,)): (5, 3, 10), (227, 1, ()): (14, 3, 28),
                 (251, 2, (-1,)): (8, 3, 24)}:
        raise ArithmeticError("Trace rank table mismatch")
    exceptional = [r for r in records if r["support"] < r["dim"]]
    if len(exceptional) != 1 or exceptional[0]["p"] != 151 or exceptional[0]["M"] != 3:
        raise ArithmeticError("Unexpected incomplete row")
    verify_exception(exceptional[0])
    # Each active row has all columns except on the exceptional cubic
    # orbit, where the three projectors exhibit one zero per row.
    zeros = sum((r["dim"]-r["support"])*((r["h"]-1)//2) for r in records)
    totals = tuple(sum(r[k] for r in records) for k in ("dim", "simple", "lower"))
    if (len(records), totals, zeros) != (53, (601, 562, 586), 3):
        raise ArithmeticError("Census mismatch")
    print("53 sign spaces, 601 active rows, 598 simultaneous rows, 3 zeros at level 453.")


if __name__ == "__main__":
    main()
