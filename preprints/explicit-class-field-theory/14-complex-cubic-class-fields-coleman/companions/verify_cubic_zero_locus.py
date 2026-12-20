"""Interval certificate for the three equal leading rates of the beta series."""
from flint import acb, arb, ctx


def require(test, label):
    if not test:
        raise ArithmeticError(label)


def det2(a):
    return a[0][0]*a[1][1]-a[0][1]*a[1][0]


def det3(a):
    return sum((-1)**j*a[0][j]*det2([r[:j]+r[j+1:] for r in a[1:]])
               for j in range(3))


def inv(a):
    d = det2(a)
    return [[a[1][1]/d, -a[0][1]/d], [-a[1][0]/d, a[0][0]/d]]


def apply(a, v):
    return [sum(r[i]*v[i] for i in range(2)) for r in a]


def differences(v):
    return [v[4]-v[1], v[6]-v[1]]


def jets(w):
    # The first five R_j and their first and second complex derivatives.
    M = 256
    r = arb(7)/10
    require(abs(w) < r and abs(w) > 0, "radius")
    err = 24*r**(M-1)/(1-r)**4
    require(err < arb("1e-35"), "tail")
    pad = acb(arb(0, err), arb(0, err))
    b = [acb(0, sum(2*(arb(2*h*k)/11).sin_pi() for h in range(2, 5)))
         for k in range(11)]
    hurwitz = [arb(0)]+[arb(2).zeta(arb(d)/11)/121 for d in range(1, 11)]
    vals = [[acb(0) for _ in range(11)] for _ in range(3)]
    for d in range(1, M+1):
        p = w**d
        vals[0][d%11] += 2*p/(d*d*(1-p))
        vals[1][d%11] += 2*p/(d*w*(1-p)**2)
        vals[2][d%11] += 2*p*(d-1+(d+1)*p)/(d*w*w*(1-p)**3)
    for k in range(1, 11):
        vals[0][k] += hurwitz[k]
    result = []
    for row in vals:
        v = {}
        for j in range(1, 6):
            v[j] = sum(b[j*k%11]*row[k] for k in range(11))+pad
            v[11-j] = -v[j]
        result.append(v)
    return result


def jacobian(rp, sig):
    return [[z.real, -z.imag] for z in (sig*x for x in differences(rp))]


def main():
    ctx.prec = 256
    sig = acb(arb(1)/12, -1)
    w0 = acb("-0.22458691286149565", "0.6280146720708255")
    rad = arb("1e-10")
    box = w0+acb(arb(0, rad), arb(0, rad))
    r0, p0, _ = jets(w0)
    r, p, q = jets(box)
    J = jacobian(p, sig)
    J0inv = inv(jacobian(p0, sig))
    shift = apply(J0inv, [(sig*z).real for z in differences(r0)])
    require(all(abs(x) < arb("1e-13") for x in shift), "centre")
    for j in range(2):
        require(sum(abs(int(i==j)-sum(J0inv[j][k]*J[k][i] for k in range(2)))
                    for i in range(2)) < arb("0.001"), "contraction")
    require(6 < det2(J) < 7, "real Jacobian")
    require(abs(det2([differences(r), [sig*z for z in differences(p)]])) > 12,
            "complex Jacobian")

    def solve(v):
        return -acb(*apply(inv(J), [z.real for z in v]))

    wp = solve(differences(r))
    wpp = solve([2*dp*wp+sig*dq*wp**2
                 for dp,dq in zip(differences(p), differences(q))])
    require(abs(wp)>2, "nonconstant curve")
    m = {j:(sig*r[j]).real for j in r}
    require(arb(".89") < m[1] < arb(".90")
            and arb(".002") < m[2] < arb(".005")
            and arb(".22") < m[3] < arb(".24"), "three rates")
    require(all(m[j] < arb(".24") for j in r if j not in (1,4,6)), "gap")
    W = det3([[m[j], (r[j]+sig*p[j]*wp).real,
               (2*p[j]*wp+sig*(q[j]*wp**2+p[j]*wpp)).real] for j in (1,2,3)])
    require(8 < W < 9, "Wronskian")
    roots = [(acb(2*j)/11).exp_pi_i() for j in (1,4,6)]
    E = det3([[x*x-1, x*x-1/x, x**3] for x in roots])
    require(abs(E)>7, "P_8 coefficient")
    print("det J =", det2(J).str(10))
    print("rates =", *(m[j].str(10) for j in (1,2,3)))
    print("Wronskian =", W.str(10))
    print("Three-character cusp certificate passed.")


if __name__ == "__main__":
    main()
