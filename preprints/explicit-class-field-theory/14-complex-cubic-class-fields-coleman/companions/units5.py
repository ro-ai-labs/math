"""Accelerated direct analytic ratios for the fifth elliptic gamma period."""
from math import prod

from flint import acb, acb_mat, arb, ctx

from orbit45 import orbits, powers
from phase45 import phase_table
from units4 import embedding, recognize
from verify_cyclic_trace import e, require


def analytic():
    points, ids, reps, _, _ = orbits(5)
    phase = phase_table(5)
    N = len(points)
    tol = arb(2)**(32-ctx.prec)
    with ctx.extraprec(48):
        beta, _ = embedding()
        lam = beta**2+beta-3
        T, S = (lam-1)/19, (1-1/lam)/19
        q, p = e(T), e(S)
        u, v = abs(q), abs(p)
        require(0 < u < 1 and 0 < v < 1, "periods")
        w = e(arb(1)/19)

        # Remove the rectangle 0 <= i < 2, 0 <= j < 24 before summation.
        factors = [x*y for x in powers(q, 2) for y in powers(p, 24)]
        step, block = 64, 1
        while True:
            M = step*block
            tail = sum(2*r**(M+1)/((M+1)*(1-r)*(1-u)*(1-v))
                       for r in (u**2, v**24, u**2*v**24))
            if tail < tol:
                break
            block += 1
        coeff = []
        for i in range(1, M+1):
            t, s = q**i, p**i
            a, b = t**2, s**24
            g = (a+b-a*b)/(i*(1-t)*(1-s))
            coeff.append((g*(w**(i % 19)-1), g*(w**((-i) % 19)-1)))
        table = acb_mat([[coeff[j*step+i][l] for l in range(2) for j in range(block)]
                         for i in range(step)])

        # Evaluate both shifts by a matrix product on chunks of 384 points.
        vals = [[acb(0), acb(0)] for _ in reps]
        side = [[acb(1), acb(1)] for _ in reps]
        chunk = 384
        for start in range(1, N, chunk):
            aa = [e((r+t*T+s*S)/N) for r, t, s in points[start:start+chunk]]
            require(all(abs(a) < 1 for a in aa), "strip")
            rows = acb_mat([powers(a, step) for a in aa])*table
            for i, a in enumerate(aa):
                j = ids[i+start]
                high = powers(a**step, block)
                vals[j][0] += a*sum(rows[i, b]*x for b, x in enumerate(high))
                vals[j][1] += a*sum(rows[i, b+block]*x for b, x in enumerate(high))
                raw = prod(1-h*a for h in factors)
                for l, c in enumerate((a*w, a/w)):
                    side[j][l] *= raw/prod(1-h*c for h in factors)

        # Reflection supplies the numerator from the opposite point and shift.
        err = arb(0, (10*tol).upper())
        pad = acb(err, err)
        base = []
        for i, k in enumerate(reps):
            j = ids[N-k]
            z = w**phase[k][2]*(vals[i][0]-vals[j][1]+pad).exp()*side[i][0]/side[j][1]
            base.append(z)
        require(all(abs(v) < 8 and abs(v) > arb(1)/36 for v in base), "sizes")
        return {k: base[ids[k]] for k in range(1, N)}
