"""Paper 07. The full Heegner orbit at conductor 431.

Recover the abscissa polynomial by a height bound at every embedding.
Enclose the two determinants and the geometric bounds used for saturation.
The class-field action, the height formula and the energy estimate are
manuscript inputs. All analytic inequalities here use Arb balls.
"""

from math import gcd, isqrt

from flint import arb, arb_mat, ctx, fmpz_mat

from verify_paper7_cubic_trace import (
    BOUND, P, check, cm_integrals, coefficients, legendre, period_data,
    reduced_forms, theta,
)

# Coefficients in ascending order, also used in verify_paper7_hilbert_selmer.gp.
ABSCISSA = [
    -69277, -416246, -1624514, -152795, 1178277, 2762460, -676949,
    -1320482, -1291791, 1240342, 534623, 134350, -427868, 48661, 48254,
    56130, -9198, 5393, -1299, 633, 374, 49,
]


def represents(form, n):
    """Primitive representation by Q via 4aQ = (2ax+by)^2 + 431 y^2."""
    a, b, _ = form
    for y in range(isqrt(4*a*n//P)+1):
        m = 4*a*n-P*y*y
        s = isqrt(m)
        if s*s == m:
            for z in (s, -s):
                x, rem = divmod(z-b*y, 2*a)
                if rem == 0 and gcd(x, y) == 1:
                    return True
    return False


def class_order():
    """Recover powers of the prime above 3 up to inversion."""
    forms = [f for f in reduced_forms(P) if f[1] > 0]
    ordered = []
    for i in range(11):
        f, = [f for f in forms if represents(f, 3**i)]
        ordered.append(f)
    check(len(set(ordered)) == len(forms) == 11, "Class order")
    return ordered + [(a, -b, c) for a, b, c in ordered[:0:-1]]


def pairings(a, forms, area):
    """Inverse Fourier coefficients of the character heights, normalized over K."""
    c = 4*arb.pi()/arb(P**3).sqrt().sqrt()
    end = c*arb(BOUND).sqrt()
    scale = arb(P).sqrt()/area
    tail = 64*c**(-3)*(-end).exp()*(end**2+2*end+2)*scale
    tail *= (arb.pi()/(2*end)).sqrt()
    check(end > 23 and tail*500 < 1, "Scaled Bessel tail")
    # Collect all square divisors first. The same weights work in every class.
    kernel = [0]+[4*(c*arb(n).sqrt()).bessel_k(0)/n for n in range(1, BOUND+1)]
    weights = [arb(0)]*(BOUND+1)
    for k in range(1, isqrt(BOUND)+1):
        factor = k*legendre(k, P)
        for i in range(1, BOUND//(k*k)+1):
            weights[i] += factor*kernel[i*k*k]
    weights = [w*z for w, z in zip(weights, a)]
    row = []
    for form in forms[:11]:
        counts = theta(form, BOUND)
        value = sum(w*n for n, w in zip(counts, weights) if n)*scale/2
        row.append(value+arb(0, tail.upper()))
    check(44 < row[0] < 45, "Principal coefficient")
    print(f"Principal height coefficient {row[0]}, scaled tail < {tail.upper()}.")
    return row + row[:0:-1]


def recover(a, forms, row, w, tau):
    """Bound the polynomial at every embedding and compare to the product formula."""
    height = row[0]/42 + arb(1800).log()/3
    loss = 21*height + arb(sum(map(abs, ABSCISSA))).log()
    check(height < arb(18)/5 and loss < 93, "Polynomial height")
    values = []
    for z in cm_integrals(a, forms, cutoff=16000):
        x = (z/w).elliptic_p(tau)/w**2-arb(1)/12
        v = 0
        for coef in reversed(ABSCISSA):
            v = v*x + coef
        values.append(abs(v))
    check(len(values) == 21 and all(v < arb(-100).exp() for v in values),
          "Not enough precision for the norm argument")
    print(f"All 21 residuals < exp(-100). Absolute logarithmic height < {loss.upper()}.")


def reflection_basis(m):
    """Coefficients of the displayed pure reflection basis in cyclic order."""
    def delta(j):
        return [int(i == j % m) for i in range(m)]

    def basis(i):
        if m == 7:
            return [x+y-2*z for x, y, z in zip(delta(i), delta(-i), delta(0))]
        return [a+b-c-d for a, b, c, d in
                zip(delta(i+10), delta(i-10), delta(i+4), delta(i-4))]

    if m == 7:
        return [basis(i) for i in range(1, 4)]
    return [basis(0)] + [[x+y for x, y in zip(basis(i), basis(-i))]
                         for i in range(1, 6)]


def pure_gram(row, m):
    """Absolute x-height pairing on the two reflection lattices."""
    vectors = reflection_basis(m)

    def entry(v, w):
        # Combine integer coefficients before interval evaluation.
        weights = [0]*11
        for k in range(21):
            weights[min(k, 21-k)] += sum(x*w[(i-k) % m] for i, x in enumerate(v))
        return sum(c*y for c, y in zip(weights, row))/(8*m)

    return arb_mat([[entry(v, w) for w in vectors] for v in vectors])


def spectral_check(row, area):
    """Reconstruct the eleven distinct character parameters of the Gram matrix."""
    heights = [sum(x*(2*arb.pi()*j*k/21).cos() for k, x in enumerate(row))
               for j in range(11)]
    derivatives = [b*area/arb(P).sqrt() for b in heights]
    check(all(1 < d < 30 for d in derivatives), "Character derivative bounds")
    check(4 < heights[0] < 5 and 8 < heights[7] < 9, "Trivial and cubic characters")
    # In each primitive reflection space the Gram operator has one
    # eigenvalue per inverse pair. Change back to the displayed basis.
    for m, labels, volume_squared in ((7, [3, 6, 9], 56),
                                      (21, [1, 2, 4, 5, 8, 10], 12096)):
        basis = fmpz_mat(reflection_basis(m))
        check((basis*basis.transpose()).det() == volume_squared, "Euclidean volume")
        det = arb(volume_squared)
        for j in labels:
            det *= heights[j]/(8*m)
        check(det.overlaps(pure_gram(row, m).det()), "Spectral determinant")
    print("All 21 character derivatives lie strictly between 1 and 30.")


def geometric_bounds(row, tau):
    """Check energy lower bounds and Blichfeldt's determinant estimates."""
    check(arb(3)/4 < tau.imag < 1 and tau.real == arb(1)/2, "Period shape")
    pi = arb.pi()
    check(6/(pi*(pi.exp()-1)) < arb(9)/100, "Archimedean tail")
    for m, dim, det_max, minimum, limit in (
            (7, 3, arb(16)/5, arb(7)/100, 170),
            (21, 6, arb(11), arb(1)/10, 22000)):
        n = 8*m
        lower = ((arb(1)/24-arb(1)/(6*n))*arb(P).log()-(arb(n).log()+arb(18)/100)/n)/2
        check(lower > minimum, "Energy bound")
        determinant = pure_gram(row, m).det()
        check(0 < determinant < det_max, f"Determinant bound at {m}: {determinant}")
        constant = (2/pi)**dim*(2+arb(dim)/2).gamma()**2
        upper = (constant*det_max/minimum**dim).sqrt()
        check(upper < limit, "Index bound")
        print(f"Order {m}, determinant {determinant}, height > {float(minimum):.2f}, "
              f"index < {limit}.")


def main():
    a = coefficients()
    forms = class_order()
    with ctx.workprec(320):
        w, tau, area = period_data()
        row = pairings(a, forms, area)
        spectral_check(row, area)
        recover(a, forms, row, w, tau)
        geometric_bounds(row, tau)


if __name__ == "__main__":
    main()
