"""Additional exact checks for the two-ideal obstruction in Paper 14.

The default checks the finite cofactor sieve and geometric bound conditional
on the degree 3^35 certificate. To check that certificate as well run
python3 -BO verify_smoothing_tail.py --full with python-flint 0.9.0.
The large gcd took around four minutes and 1.2 GiB in the initial check.
"""
import argparse
from fractions import Fraction
from math import gcd


def require(ok, why):
    if not ok:
        raise ArithmeticError(why)


def exclude(n, J):
    """Exclude L = 2*3^n*j+1 for j <= J by necessary congruences."""
    m=3**n
    require(n >= 36 and 2*m+1 > 999, "sieve range")
    # For L=2mj+1 prime the values -13 and 17 must be quadratic residues.
    # By reciprocity this depends only on j modulo 2*13*17.
    B=2*13*17
    allowed = bytes(
        int(pow(2*m*j+1, 6, 13) == (12 if j % 2 else 1)
            and pow(2*m*j+1, 8, 17) == 1)
        for j in range(B)
    )
    require(sum(allowed)==96,"quadratic residue count")
    mark=bytearray(allowed*(J//B+1))
    mark[0]=0
    # Erase candidates visibly composite. All tested divisors are much smaller than L.
    for p in range(5,1000,2):
        if gcd(p,6)==1:
            j=(-pow(2*m,-1,p))%p
            mark[j:J+1:p]=bytes((J-j)//p+1)
    j=mark.find(1,1,J+1)
    tests=0
    while j!=-1:
        L=2*m*j+1
        require(pow(-13,m,L)!=1 or pow(17,m//3,L)!=1,
                ("possible obstruction",n,j,L))
        tests+=1
        j=mark.find(1,j+1,J+1)
    print("checked n",n,"cofactors through",J,"power tests",tests,flush=True)


def density_bound(J):
    """Check the lattice, inclusion-exclusion and geometric majorants."""
    primes = (5, 7, 11, 19, 23, 29, 31)
    for p in primes:
        require(all(p % k for k in range(2, p)), "sieve primes")
        require(gcd(p, 6 * 13 * 17) == 1, "CRT independence")

    # Each nonempty or empty subset of the seven primes gives one
    # progression per quadratic class, with endpoint error at most one.
    a = 96 * 2**len(primes)
    d = Fraction(96, 2 * 13 * 17)
    for p in primes:
        d *= Fraction(p - 1, p)
    require(a == 12288 and d == Fraction(9953280, 86822723), "sieve constants")

    def lower_exp(x, count):
        term = total = Fraction(1)
        for k in range(1, count + 1):
            term *= Fraction(x, k)
            total += term
        return total

    # The first two terms of 2*atanh(1/2) give log(3) > 13/12.
    g = Fraction(7, 6)
    require(3 * g**2 > 4, "Minkowski area")
    require(lower_exp(1, 2) > 2 and lower_exp(Fraction(29, 10), 8) > 17,
            "upper bounds for log(2) and log(17)")
    require(2 * J * 3**36 > 3**51, "obstructions exceed 3^51")
    require(16 * (Fraction(1, 3**18) + g * Fraction(29, 10))
            < 51 * Fraction(13, 12), "h below sqrt(m)/16")
    intercept = Fraction(63, 20)
    slope = Fraction(11, 20)
    require(1 + Fraction(3**18, 16 * J) / d < 23 < lower_exp(intercept, 8),
            "initial logarithm")
    require(lower_exp(2 * slope, 5) > 3, "log(3) below 11/10")

    # Extend the positive majorant for 36..48 to infinity, then include
    # the full harmonic estimate for n >= 49. Both sums are geometric.
    first = (Fraction(3, 2) * (Fraction(a, J) + intercept * d)
             + Fraction(3, 4) * slope * d) / (2 * 3**36)
    rest = (Fraction(3, 2) * (1 + 49 * slope)
            + Fraction(3, 4) * slope) / (2 * 3**49)
    require(first + rest < Fraction(2, 10**18), "density deficit")
    print("Conditional density deficit below 2e-18. Exact majorant:",
          first + rest, flush=True)


def certificate(full):
    m, k = 3**35, 6299391895234410
    v, w = (-5087955,160093486), (-314579607,64977149)
    require(0 <= k < m and (pow(13,k,3*m)+17)%(3*m) == 0, "shift")
    require(k % 3 == 0 and 13 % 9 == 4 and -17 % 9 == 1, "shift modulo three")
    require(all((x+k*y)%m == 0 for x,y in (v,w)), "basis vectors")
    require(abs(v[0]*w[1]-v[1]*w[0]) == m, "index")
    if not full:
        print("Checked the shift and basis. Use --full for the gcd.",flush=True)
        return
    from flint import fmpz
    def difference(t):
        return fmpz(17)**t[1] - fmpz(-13)**(-t[0])
    x, y = difference(v), difference(w)
    require((x.bit_length(),y.bit_length()) == (654376176,1164082873),"gcd input sizes")
    require(x.gcd(y) == 2, "gcd at degree 3^35")
    print("Gcd at degree 3^35 is 2.",flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full",action="store_true",help="verify the large gcd")
    args = parser.parse_args()
    certificate(args.full)
    J = 10**7
    for n in range(36,49):
        exclude(n,J)
    for n, bound in ((49, 6), (50, 2)):
        require(J // 3**(n - 36) == bound, "last cofactor ranges")
        exclude(n, bound)
    require(3**15 > J and 2*J*3**36 > 3*10**24, "infinite cofactor cutoff")
    density_bound(J)


if __name__ == "__main__":
    main()
