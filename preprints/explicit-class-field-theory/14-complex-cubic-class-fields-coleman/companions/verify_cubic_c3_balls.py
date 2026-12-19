"""Independent complex-place check of the cubic example, python-flint 0.9.0."""
from flint import acb, acb_mat, arb, ctx, fmpz_poly

def check(ok, detail):
    if not ok:
        raise ArithmeticError(detail)

def main():
    ctx.prec = 256
    theta, = [z for z, m in fmpz_poly([-1, 1, 0, 1]).complex_roots() if z.imag > 0]
    zeta = acb(-1, arb(3).sqrt()) / 2
    def u(z):
        k = (250 + 46*theta + 146*theta**2 + (33 + 20*theta + 4*theta**2)*z)/81
        return (theta**2 - theta*z**2) * k**3
    a, b = u(zeta), u(zeta**2)
    check(abs(1-a) < arb(1)/800 and abs(1-b) < arb(1)/800, "principal neighbourhood")
    r, s = (a.log()/3).exp(), (b.log()/3).exp()
    A = [acb(1), r*s*s, r*r*s]
    H = [[1,1,1], [1,b,a*b], [1,a*b,a]]
    J = [[sum(H[i][j]*zeta**(-i*g-j*h) for i in range(3) for j in range(3))/9
          for h in range(3)] for g in range(3)]
    Jerr = sum(abs(J[g][h] - int(g==h==0)) for g in range(3) for h in range(3))
    check(Jerr < arb(1)/128, "tensor norm")
    X = [sum(A[i]*zeta**(i*j) for i in range(3))/3 for j in range(3)]
    check(sum(X).contains(1), "trace enclosure")
    Aerr = sum(abs(x-int(i==0)) for i,x in enumerate(X))
    check(Aerr < arb(2)/799, "orbit norm")
    for mask in range(1,8):
        I = [i for i in range(3) if (mask >> i)&1]
        M = acb_mat([[X[(j-i)%3] for j in I] for i in I])
        check(abs(M.det()) > 0, ("compression", mask))
    print("tensor distance", Jerr)
    print("orbit distance", Aerr)
    print("x0", X[0])
    print("PASS 7 principal compressions and principal branches")

if __name__ == "__main__":
    main()
