"""First split ray layer. Verify an integral unit and saturation by exact residues.

Uses python-flint 0.9.0. The independent analytic upper bound is in
verify_rank81_index.py. The GP verifier supplies the lower-field class number.
"""

from math import isqrt

from flint import acb, arb, ctx, fmpz_mpoly_ctx

def cubic_root():
    scale = 2**1300
    lo, hi = 0, scale
    while hi - lo > 1:
        m = (lo + hi) // 2
        if m**3 + m * scale**2 < scale**3:
            lo = m
        else:
            hi = m
    r = arb(lo, 1) / scale
    return acb(-r / 2, (1 + 3*r*r/4).sqrt())


COEFF = (
    126122206, 182433550, -538267125, 82275556, -168709193, 70535751,
    -127771834, -94567177, 413035932, 156226285, -198569941, -44539893,
    -103693513, -101968472, 372165255, 59832531, -57892151, -43669164,
)


def value(t, w, r):
    return sum(a*t**(i % 3)*w**(i//3 % 2)*r**(i//6) for i,a in enumerate(COEFF))


def unit_identities():
    ring = fmpz_mpoly_ctx.get(("t", "w", "r"))
    t, w, r = ring.gens()
    y = value(t, w, r)
    s = r*r-2
    for z in (y*value(t, 1-w, r), y*value(t, w, s)*value(t, w, 2-r-r*r)):
        for f in (t**3+t-1, w*w-w+3, r**3-3*r+1):
            z %= f
        if z != 1:
            raise ArithmeticError("norm-one identity")


def primes(bound):
    for p in range(2, bound):
        if all(p % i for i in range(2, isqrt(p)+1)):
            yield p


def certify(q):
    # Representatives of every line in F_q^2.
    pending = {(1, b) for b in range(q)} | {(0, 1)}
    for p in primes(20000):
        if p in (3, 11, 31) or (p-1) % q or p % 9 not in (1, 8):
            continue
        t = next((i for i in range(p) if (i**3+i-1) % p == 0), None)
        w = next((i for i in range(p) if (i*i-i+3) % p == 0), None)
        if t is None or w is None:
            continue
        r = next(i for i in range(p) if (i**3-3*i+1) % p == 0)
        for _ in range(3):
            s = (r*r-2) % p
            y, z = value(t, w, r) % p, value(t, w, s) % p
            if not (y*z % p):
                raise ArithmeticError("unit vanished")
            pending = {(a,b) for a,b in pending
                       if pow(pow(y,a,p)*pow(z,b,p), (p-1)//q, p) == 1}
            if not pending:
                return p
            r = s
    raise ArithmeticError((q, pending))


def main():
    unit_identities()
    ctx.prec = 420
    t = cubic_root()
    w = acb(1, arb(11).sqrt())/2
    r = 2*(2*arb.pi()/9).cos()
    logs = []
    for _ in range(3):
        logs.append(2*abs(value(t, w, r)).log())
        r = r*r-2
    size = 3*sum(x*x for x in logs)/2
    low = 12/arb(3).sqrt()*(arb(33)**(arb(3)/4)/2).acosh()
    if not (5516 < size < 5517 and 10*low > 181 and 2*size/low**2 < 34):
        raise ArithmeticError("covolume bound")
    witnesses = [(q, certify(q)) for q in primes(34)]
    if not all(p <= 6263 for _, p in witnesses):
        raise ArithmeticError("prime witness bound")
    print(f"Squared coefficient {size.str(15)}. Index < 34.")
    print("Saturation witnesses (prime, last residue characteristic)", witnesses)
    print("PASS. Both norms and the finite saturation tests hold.")


if __name__ == "__main__":
    main()
