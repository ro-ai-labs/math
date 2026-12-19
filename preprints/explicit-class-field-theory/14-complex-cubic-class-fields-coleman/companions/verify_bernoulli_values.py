"""Direct ball check for the four Bernoulli triangles at R = 9.

Run python3 -BO. Uses only python-flint 0.9.0 and the local cubic root
isolation routine. No triangle summation, lattice transports or cached balls.
"""

from flint import acb, arb, ctx

from verify_base_phase import cubic_root


def require(condition, reason):
    if not condition:
        raise ArithmeticError(reason)


def shifts(p):
    # Enumerate independently in the periods of each edge.
    residue = {13: (-2, 1, 5), 17: (-1, 6, 5), 1: (-1, -5, -2)}[p]
    labels = {sign*pow(2, j, 9) % 9: j for j in range(3) for sign in (-1, 1)}
    for h in (1, 3, 4, 5, 9):
        for x in range(h*residue[0] % 11, 99, 11):
            for y in range(h*residue[1] % 11, 99, 11):
                for z in range(h*residue[2] % 11, 99, 11):
                    if p == 13:
                        a, b, c = z, -x-3*z, 3*x-y+6*z
                    elif p == 17:
                        a, b, c = z, x+2*z, 2*x+y+6*z
                    else:
                        a, b, c = -y, z, -x
                    # Determinant of multiplication by a + b*theta + c*theta^2.
                    norm = (a*((a-c)**2-b*(c-b)) - c*(b*(a-c)-c*(c-b))
                            + b*(b*b-c*(a-c)))
                    if norm % 3:
                        yield labels[(7*norm) % 9], x, y, z  # 7*121 = 1 mod 9


def product_bins(p, t):
    alpha, beta, gamma = {
        13: (-t+3*t*t, -t*t, 1-3*t+6*t*t),
        17: (t+2*t*t, t*t, 1+2*t+6*t*t),
        1: (-t*t, acb(-1), t),
    }[p]
    tau, sigma = -alpha/gamma, beta/gamma
    q, r = (2*tau).exp_pi_i(), (2*sigma).exp_pi_i()
    rho = arb(3)/4
    require(abs(q) < rho and abs(r) < rho, "period decay")
    length = 220
    weights = [(1/((1-q**h)*(1-r**h))-1)/h for h in range(1, length+1)]
    logs = [acb(0) for _ in range(3)]
    counts = [0]*3
    for j, x, y, z in shifts(p):
        point = ((99-x)*tau + y*sigma + z)/99
        a, b = (2*point).exp_pi_i(), (2*(tau+sigma-point)).exp_pi_i()
        require(abs(a) < 1 and abs(b) < 1, "strip")
        logs[j] += (1-a).log() - (1-b).log()
        ah, bh = a, b
        for weight in weights:
            logs[j] += (bh-ah)*weight
            ah, bh = ah*a, bh*b
        counts[j] += 1
    require(counts == [720]*3, "bin counts")
    tail = 720*4*rho**(length+1)/((length+1)*(1-rho)**3)
    error = arb(0, tail)
    return [(w+acb(error, error)).exp() for w in logs]


def main():
    ctx.prec = 192
    t = cubic_root()
    table = {
        13: [(217, 109, -247, 3861), (-269686, 53189, -9539, 169884),
             (192638, -48871, 17929, 169884)],
        17: [(-9079, 248, -344, 5049), (175507, 16156, -2644, 55539),
             (-6508, -1480, 520, 5049)],
    }
    unit = abs((t+t*t+(-2-t).sqrt())/2)
    if unit < 1:
        unit = 1/unit
    require(unit > 1, "choice of base unit")
    d = (-217*t+59*t*t)/2178
    products = {p: product_bins(p, t) for p in (1, 13, 17)}
    printed = {
        1: (1373083479, 38971386062, 21213407731),
        13: (2320224570, 506451732740, 1536641601),
        17: (2758859814, 412772414264, 1495512990),
    }
    tol = arb(1)/10**20
    for p, bins in products.items():
        for x, y in zip(bins, printed[p]):
            require(abs(10**10*abs(x) - y) < 1, ("printed value", p, x))
        total = abs(bins[0]*bins[1]*bins[2])
        factor = -1 if p == 13 else 1
        expected = unit**2 * (arb.pi()*d.imag*factor/p).exp()
        require(abs(total/expected - 1) < tol, ("total", p, total, expected))
        if p != 1:
            for j, (a, b, c, den) in enumerate(table[p]):
                rhs = (2*(a+b*t+c*t*t)/den).exp_pi_i()
                ratio = products[1][j]/bins[j]/rhs
                require(abs(ratio-1) < tol, ("triangle", p, j, ratio))
    print("PASS six complex comparisons and three total moduli at R = 9, relative error < 1e-20")


if __name__ == "__main__":
    main()
