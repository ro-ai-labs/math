"""A finite-field minor certificate for the size eleven Fourier obstruction.

The matrices are unnormalized. Rank of each characteristic-zero projector
is read from its trace, then the nonzero minors are certified by reduction.
Run with python3 -IBO. Standard library only.
"""
from itertools import permutations
from math import isqrt, prod

p, n, zeta = 661, 11, 634
X = range(n)


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


def det(cols):
    # First r nonzero frequency rows, for r columns.
    return sum((-1)**sum(a > b for j, a in enumerate(pi) for b in pi[j+1:])
               * prod(col[h+1] for col, h in zip(cols, pi))
               for pi in permutations(range(len(cols)))) % p


def check(delta):
    def w(x):
        return pow(zeta, x % n, p)

    U = [[w(-delta*(6*i*i+i*j)) for j in X] for i in X]

    def mul(A, B):
        return [[sum(A[i][k]*B[k][j] for k in X) % p for j in X] for i in X]

    V = mul(U, U)
    scalar = n*sum(w(-6*delta*i*i) for i in X) % p
    require(mul(V, U) == [[scalar*(i == j) for j in X] for i in X], "cube")
    roots = [r for r in range(1, p) if pow(r, 3, p) == scalar]
    require(len(roots) == 3, "three eigenvalues")
    for r in roots:
        Q = [[((i == j)+pow(r,-1,p)*U[i][j]+pow(r,-2,p)*V[i][j]) % p
              for j in X] for i in X]
        def component(sign):
            M = [[(Q[i][j]+sign*Q[-i][j]) % p for j in X] for i in X]
            return M, sum(M[i][i] for i in X)*pow(6,-1,p) % p
        E, de = component(1)
        O, do = component(-1)
        require(de == 2 and do in (1, 2), "trace ranks")
        require(E[0][0], "even functional at zero")
        y = [(E[i][1]*E[0][0]-E[i][0]*E[0][1]) % p for i in X]
        cols = [[O[i][j]*O[i][k] % p for i in X]
                for j in range(1, do+1) for k in range(j, do+1)]
        mat = cols+[[a*a % p for a in y], [a*E[i][0] % p for i, a in enumerate(y)]]
        minor = det(mat)
        require(minor != 0, "odd products and even products")
        v = [E[i][0]**2 % p for i in X]
        v1 = det(mat[:-2]+[v, mat[-1]])
        v2 = det(mat[:-1]+[v])
        discr = (v2**2+4*minor*v1) % p
        require(discr, "nonzero quadratic coefficient")
        if delta == 1:
            print("lambda, even rank, odd rank, E00, minor, leading coefficient:",
                  r, de, do, E[0][0], minor, discr)


if __name__ == "__main__":
    require(all(p % k for k in range(2, isqrt(p)+1)), "prime")
    require(zeta != 1 and pow(zeta,n,p) == 1, "primitive eleventh root")
    for delta in range(1, n):
        check(delta)
    print("PASS all 10 pairings and 30 eigenspaces over a characteristic-zero field.")
