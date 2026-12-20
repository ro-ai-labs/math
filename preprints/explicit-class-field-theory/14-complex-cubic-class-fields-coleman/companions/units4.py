"""Direct Acb elliptic gamma ratios and integer reconstruction in the cubic field."""
from functools import lru_cache

from flint import acb_poly, arb, arb_mat, ctx, fmpz_poly

from orbit45 import tables, orbits
from verify_cyclic_trace import e, require
from phase45 import phase_table


@lru_cache(None)
def _embedding(prec):
    bs = acb_poly([-1, -1, 0, 1]).roots(tol=arb(2)**(20-prec), maxprec=prec*3)
    beta, = [b for b in bs if b.imag < 0]
    real, = [b.real for b in bs if b.imag.contains(0)]
    return beta, real


def embedding():
    return _embedding(ctx.prec)


@lru_cache(None)
def _rounding(prec, shift):
    beta, real = embedding()
    matrix = arb_mat([[1, real, real**2], [1, beta.real, (beta**2).real],
                      [0, beta.imag, (beta**2).imag]])
    return matrix.inv(), beta**(-shift), fmpz_poly([0, 1])**shift


def recognize(z, shift=60):
    """Propose an integer of K. No assertion of equality from rounding."""
    inverse, b, scale = _rounding(ctx.prec, shift)
    z = z*b
    coords = (inverse*arb_mat([[0], [z.real], [z.imag]])).entries()
    rounded = [(u+arb(1)/2).floor().unique_fmpz() for u in coords]
    require(None not in rounded, "ambiguous rounding")
    t = fmpz_poly(rounded)*scale % fmpz_poly([-1, -1, 0, 1])
    return tuple(int(t[i]) for i in range(3))


def analytic():
    phase = phase_table(4)
    _, ids, reps, _, _ = orbits(4)
    zeta = [e(arb(i)/19) for i in range(19)]
    rows, _ = tables(4)
    base = [zeta[phase[k][2]]*row[0][1] for k, row in zip(reps, rows)]
    require(all(abs(v) < 11 and abs(v) > arb(1)/11 for v in base), "sizes")
    for j, k in enumerate(reps):
        l, m, _ = phase[k]
        for s in (-1, 1):
            for i in range(9):
                t = s*pow(6, i, 19) % 19
                v = rows[j][0][t]*zeta[(l*t+m*t*t-52*t**3) % 19]
                h = s*k*pow(642, -i, 1295) % 1295
                require(v.overlaps(base[ids[h]]**s), ("transport", k, t))
    return {i: base[ids[i]] for i in range(1, 1295)}
