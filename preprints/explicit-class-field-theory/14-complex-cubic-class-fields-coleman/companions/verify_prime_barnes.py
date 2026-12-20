"""Exact checks for inert primes in the cubic field products, standard library only."""
from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import comb, gcd

CHI = tuple(0 if not n else 1 if pow(n, 5, 11) == 1 else -1 for n in range(11))
H = (-1, -4, 8)


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


def simplex(d, n):
    if not d:
        yield ()
    else:
        for i in range(n + 1):
            for m in simplex(d-1, n-i):
                yield (i, *m)


def indices(R):
    if R == 1:
        return {0: 0}
    return {s*pow(2, j, R) % R: j for s in (-1, 1) for j in range(R//3)}


def norm(t, i, j, k):
    # t + i*a + j*a*theta^2 + k*a*theta^3 in the power basis
    x, y, z = t+i+j+k, i-j, j-k
    return x**3 - 2*x*x*z + x*z*z + x*y*y - 3*x*y*z + y**3 + y*z*z + z**3


def residue(t, b):
    return (t + sum(x*h for x,h in zip(b, H))) % 11


def cumulative(R, through):
    bins = indices(R)
    row = [0] * (1 if R == 1 else R//3)
    table = [tuple(row)]
    for s in range(1, through+1):
        for t in (1, 2):
            for i in range(s-t+1):
                for j in range(s-t-i+1):
                    b = (i,j,s-t-i-j)
                    col = bins.get(norm(t,*b) % R)
                    if col is not None:
                        row[col] += CHI[residue(t,b)]
        table.append(tuple(row))
    return table


def remainder3(poly, monic):
    """Polynomial division in F_3, ascending powers."""
    a = list(poly)
    for k in range(len(a)-len(monic), -1, -1):
        lead = a[k+len(monic)-1]
        for j,c in enumerate(monic):
            a[k+j] = (a[k+j]-lead*c) % 3
    return tuple(a[:len(monic)-1])


def check_pole_certificate(rows):
    """Verify every coefficient of the three leading blocks at conductor nine."""
    factors = ((2,0,1,2,1,1), (2,2,1,2,0,1))
    for f in factors:
        require(not any(remainder3((1,)*11, f)), "factor of Phi_11")
    expected = ((6,(0,2,0,0,2,2,1,1,0,0,1)),
                (4,(0,1,1,1,0,2,1,0,2,2,2)),
                (0,(0,2,1,1,1,0,0,2,2,2,1)))
    for r,(d,want) in enumerate(expected):
        a = [0] + [sum(comb(j,r)*(rows[s][j]-rows[s-1][j]) for j in range(3))
                   for s in range(1,100)]
        for t in range(d+1):
            block = tuple(sum(comb(s//11,t)*a[s] for s in range(b,100,11)) % 3
                          for b in range(11))
            require(block == (want if t == d else (0,)*11), ("pole block",r,t))
        u, v = (remainder3(want, f) for f in factors)
        require(u[4] == (2,1,2)[r] and v[0] == (2,2,0)[r] and (r != 2 or v[1] == 1),
                ("pole at primitive root",r))
        require(9-d == 3*r+3-r%2, ("initial order",r))


def rank3(rows):
    a = [list(row) for row in rows]
    n = len(rows)
    for i in range(n):
        k = next((j for j in range(i,n) if a[j][i] % 3),None)
        require(k is not None, "rank modulo three")
        a[i],a[k] = a[k],a[i]
        for j in range(i+1,n):
            c = a[j][i]*a[i][i] % 3
            a[j] = [(x-c*y)%3 for x,y in zip(a[j],a[i])]


def check_covariance(B, p, answer):
    # Solve (I-chi(p)P) g = B on mean-zero functions.
    q = Fraction
    sign = CHI[p % 11]
    g = []
    for x in range(11):
        value = sum(q(sign**j, p**j) * sum(B[(p**j*x+i)%11]
                    for i in range(pow(p,j,11))) for j in range(10))
        g.append(value/(1-q(1,p**10)))
    u = [sum(g[(p*x+d)%11] for d in range(p))/p for x in range(11)]
    require(sum(g)==0 and all(g[x]-sign*u[x]==B[x] for x in range(11)), "resolvent")
    require(sum(a*a-b*b for a,b in zip(g,u))/11 == answer, "base variance")


def antiderivative(f, h):
    g = [0]*11
    for i in range(10):
        g[(i+1)*h % 11] = g[i*h % 11] - f[i*h % 11]
    m, rem = divmod(sum(g), 11)
    require(not rem, "integral weights")
    return [x-m for x in g]


def exponents(R, N, v, t):
    """Expand the cutoff directly in the three scaled coordinates."""
    a = defaultdict(int)
    h = tuple(R*x for x in H)

    def visit(f, start, i, orders, left):
        if left and i < 3:
            g = antiderivative(f,h[i])
            visit(g,start,i+1,orders,left-1)
            more = orders.copy()
            more[i] += 1
            visit(g,start+h[i],i,more,left-1)
            return
        shifts = []
        for j in product(*(range(1+x) for x in orders)):
            c = (-1)**(1+sum(orders)-sum(j))
            for x,y in zip(orders,j):
                c *= comb(x,y)
            shifts.append((j,c))
        for w in simplex(3-i,N):
            x,y,z = (0,)*i+w
            b = f[(start+x*h[0]+y*h[1]+z*h[2])%11]
            if b:
                for (u,r,s),c in shifts:
                    a[x+u,y+r,z+s] += b*c

    visit([11**v * x for x in CHI],t,0,[0,0,0],4+10*v)
    for m in simplex(3,N):
        require(a[m] == -11**v*CHI[(t+sum(x*y for x,y in zip(m,h)))%11], "bulk")
    return [(x,y,z,c) for (x,y,z),c in a.items() if c]


def check_valuation(R, N, v, B, powers):
    """Test prime-power contributions by direct expansion in the power basis."""
    bins = indices(R)
    rows = {q:[0]*len(B[0]) for q in powers}
    table = {}
    for t in (1,2):
        for b in product(range(R), repeat=3):
            col = bins.get(norm(t,*b) % R)
            if col is None:
                continue
            r = residue(t,b)
            if r not in table:
                table[r] = exponents(R,N,v,r)
            for x,y,z,c in table[r]:
                i,j,k = b[0]+R*x,b[1]+R*y,b[2]+R*z
                g = gcd(t+i+j+k,i-j,j-k)
                for q in powers:
                    if not g%q:
                        rows[q][col] += c
    errors = {}
    for q,row in rows.items():
        b = B[(R*N//q) % (11*R)]
        d = bins[pow(q,3,R)]
        err = tuple(a+11**v*CHI[q%11]*b[(i-d)%len(b)] for i,a in enumerate(row))
        if (R*N+R*(7+10*v)+2)//q == R*N//q:
            require(not any(err), ("unchanged layer",R,N,v,q))
        errors[q] = err
    return errors


def full_lattice(rows):
    # Euclidean row operations. An upper triangular unit diagonal
    # submatrix certifies generation of the full integer lattice.
    matrix = list(rows)
    for i in range(len(rows[0])):
        while True:
            k = min((j for j in range(i,len(matrix)) if matrix[j][i]),
                    key=lambda j: abs(matrix[j][i]))
            matrix[i], matrix[k] = matrix[k], matrix[i]
            pivot = matrix[i]
            for j in range(i+1,len(matrix)):
                q = matrix[j][i]//pivot[i]
                if q:
                    matrix[j] = tuple(x-q*y for x,y in zip(matrix[j],pivot))
            if all(not r[i] for r in matrix[i+1:]):
                break
        require(abs(matrix[i][i])==1, ("integer pivot",i))


def main():
    for R in (1,9,27,81):
        full_lattice(cumulative(R,R))
    print("PASS full integer lattices at 1, 9, 27 and 81.")
    for R in (9,27,81,243):
        B = cumulative(R,4)
        P = [tuple(sum(B[s][j::3]) for j in range(3)) for s in (1,3,4)]
        require(P==[(1,0,0),(1,-1,0),(0,2,-2)], "three projection rows")
        rank3([B[s][d:]+B[s][:d] for d in range(0,R//3,3) for s in (1,3,4)])
    print("PASS projection and full rank modulo three at 9, 27, 81, 243.")
    base = cumulative(1,32)
    b = [r[0] for r in base[:11]]
    require(b == [0,1,0,-1,1,-2,1,-1,0,1,0] and base == base[:11]*3,"base table")
    check_covariance(b,2,Fraction(122,341))
    check_covariance(b,5,Fraction(890,781))
    print("PASS base period, mean and exact variances.")
    rows = cumulative(9,197)
    require(rows[:99]==rows[99:] and all(sum(column)==0 for column in zip(*rows)), "level nine")
    check_pole_certificate(rows)
    for y in product(range(3), repeat=3):
        if any(y):
            seq = [sum(a*b for a,b in zip(y,row)) % 3 for row in rows[:99]]
            period = next(d for d in (1,3,9,11,33,99) if seq[d:]+seq[:d] == seq)
            require(period == (33 if len(set(y)) == 1 else 99), ("least period",y))
    print("PASS pole orders 3, 5, 9 at every primitive eleventh root and all 26 least periods at 9.")
    for p in (2,5,7,19,41,59,71,97,101,103):
        require(all(p%d for d in range(2,p)) and all((x**3+x-1)%p for x in range(p)), "inert")
    powers = (2,4,8,16,5,25,7,19,41,59,71,97,101,103)
    a = check_valuation(1,7,0,base,powers)
    c = check_valuation(1,29,0,base,powers)
    require(a[2] == c[2], "period of correction at two")
    check_valuation(1,43,0,base,powers)
    a = check_valuation(1,7,1,base,powers)
    c = check_valuation(1,29,1,base,powers)
    require(a[2] == c[2], "period of correction at two for v=1")
    check_valuation(1,9,2,base,powers)
    check_valuation(9,4,0,rows,powers)
    check_valuation(9,8,0,rows,powers)
    print("PASS direct valuation comparisons for the expanded finite products.")


if __name__ == "__main__":
    main()
