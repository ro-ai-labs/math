// Rank certificate for four independent hits. No third-party dependencies.
// g++ -O3 -std=c++17 verify_hit_bound.cpp -o verify_hit_bound && ./verify_hit_bound
#include <algorithm>
#include <array>
#include <cstdio>
#include <stdexcept>
#include <vector>

using namespace std;
using Scalar = long long;
using Column = array<int,4>;
constexpr Scalar P = 550000001, zeta = 511464450;
constexpr Scalar theta[] = {513779862,310695381,275524759};
Scalar z[11], weight_squared[3];

void check(bool good, const char* message) {
    if (!good) throw runtime_error(message);
}

// Signed remainders are allowed. Every product of reduced entries has
// absolute value below P^2, and no unreduced sum exceeds 4 P^2.
Scalar inverse(Scalar a) {
    check(a % P != 0, "inverse of zero");
    Scalar u = 1;
    for (int e = P-2; e; e >>= 1) {
        if (e & 1) u = u*a % P;
        a = a*a % P;
    }
    return u;
}

// Translate the first entry to zero. Pick the smaller of the two signs.
int code(Column e) {
    int a = 0, b = 0;
    for (int k = 1; k < 4; k++) {
        a = 11*a + (e[k]-e[0]+11)%11;
        b = 11*b + (e[0]-e[k]+11)%11;
    }
    return min(a,b);
}

// Reduce the leading 'cols' columns, carrying along the right side.
int rref(Scalar a[][7], int cols, int* piv = nullptr) {
    int r = 0;
    for (int c = 0; c < cols && r < 4; c++) {
        int u = r;
        while (u < 4 && !a[u][c]) u++;
        if (u == 4) continue;
        if (piv) piv[r] = c;
        Scalar v = inverse(a[u][c]);
        for (int j = 0; j < 7; j++) {
            swap(a[u][j],a[r][j]);
            a[r][j] = a[r][j]*v % P;
        }
        for (int i = 0; i < 4; i++) if (i != r && a[i][c]) {
            Scalar b = a[i][c];
            for (int j = 0; j < 7; j++) a[i][j] = (a[i][j]-b*a[r][j])%P;
        }
        r++;
    }
    return r;
}

// Products of monomials in three variables. The third is the homogenizer.
int mul2[3][3], mul4[6][6];
void monomials() {
    int n = 0;
    for (int i = 0; i < 3; i++)
        for (int j = i; j < 3; j++) mul2[i][j] = mul2[j][i] = n++;
    n = 0;
    for (int i = 0; i < 3; i++) for (int j = i; j < 3; j++)
    for (int k = j; k < 3; k++) for (int l = k; l < 3; l++) {
        Column p = {i,j,k,l};
        do {
            mul4[mul2[p[0]][p[1]]][mul2[p[2]][p[3]]] = n;
        } while (next_permutation(p.begin(),p.end()));
        n++;
    }
    check(n == 15, "quartic basis");
}

bool full_rank(Scalar R[][15]) {
    for (int c = 0; c < 15; c++) {
        int r = c;
        while (r < 18 && !R[r][c]) r++;
        if (r == 18) return false;
        for (int j = c; j < 15; j++) swap(R[c][j],R[r][j]);
        Scalar v = inverse(R[c][c]);
        for (int j = c; j < 15; j++) R[c][j] = R[c][j]*v % P;
        for (int i = c+1; i < 18; i++) if (R[i][c]) {
            Scalar h = R[i][c];
            for (int j = c; j < 15; j++) R[i][j] = (R[i][j]-h*R[c][j])%P;
        }
    }
    return true;
}

bool certificate(Scalar a[][7], int *piv) {
    // Express the six unknowns as homogeneous linear forms.
    bool used[6] = {};
    for (int i = 0; i < 4; i++) used[piv[i]] = true;
    int free_col[2], n = 0;
    Scalar X[6][3] = {};
    for (int i = 0; i < 6; i++) if (!used[i]) {
        free_col[n] = i;
        X[i][n++] = 1;
    }
    for (int i = 0; i < 4; i++) {
        X[piv[i]][0] = -a[i][free_col[0]];
        X[piv[i]][1] = -a[i][free_col[1]];
        X[piv[i]][2] = a[i][6];
    }
    // Multiply the three product constraints by all quadratic monomials.
    Scalar R[18][15] = {};
    for (int i = 0; i < 3; i++) {
        Scalar f[6] = {};
        for (int j = 0; j < 3; j++) for (int k = 0; k < 3; k++)
            f[mul2[j][k]] += X[2*i][j]*X[2*i+1][k];
        f[mul2[2][2]] -= weight_squared[i];
        for (int j = 0; j < 6; j++) for (int k = 0; k < 6; k++)
            R[6*i+j][mul4[j][k]] = f[k]%P;
    }
    return full_rank(R);
}

// After signs the four points lie on at most two lines parallel to (1,1,1).
bool parallel(const array<Column,3>& e) {
    for (int a : {-1,1}) for (int b : {-1,1}) {
        int line[4];
        for (int r = 0; r < 4; r++)
            line[r] = ((11+e[0][r]+a*e[1][r])%11)*11
                     + (11+e[0][r]+b*e[2][r])%11;
        int k = 1;
        while (k < 4 && line[k] == line[0]) k++;
        if (k == 4) return true;
        int i = k+1;
        while (i < 4 && (line[i] == line[k] || line[i] == line[0])) i++;
        if (i == 4) return true;
    }
    return false;
}

int main() {
    for (Scalar i = 2; i*i <= P; i++) check(P%i, "auxiliary prime");
    z[0] = 1;
    for (int i = 1; i < 11; i++) z[i] = z[i-1]*zeta%P;
    check(zeta != 1 && z[10]*zeta%P == 1, "eleventh root");
    for (int i = 0; i < 3; i++) {
        Scalar t = theta[i];
        check((t*t%P*t+t-1)%P == 0, "cubic root");
        for (int j = 0; j < i; j++) check(t != theta[j], "distinct roots");
        Scalar a = inverse((2-t-t*t)%P);
        weight_squared[i] = a*a%P;
    }
    monomials();
    vector<Column> E;
    int id[1331] = {};
    for (int i = 0; i < 1331; i++) {
        Column e = {0,i/121,i/11%11,i%11};
        if (code(e) == i) { id[i] = E.size(); E.push_back(e); }
    }
    int M = E.size();
    check(M == 666, "number of normalized columns");
    // All permutations of the four proposed hits.
    int tr[24][666];
    Column p = {0,1,2,3};
    int g = 0;
    do {
        for (int i = 0; i < M; i++) {
            auto e = E[i];
            tr[g][i] = id[code({e[p[0]],e[p[1]],e[p[2]],e[p[3]]})];
        }
        g++;
    } while (next_permutation(p.begin(),p.end()));

    int canonical=0, repeated=0, low=0, invalid=0, special=0, pass=0, fail=0;
    Scalar rhs = 16*inverse(11)%P;
    // Equal normalized columns were treated separately. Galois symmetry
    // permits sorting the remaining three columns into increasing order.
    for (int i=0; i<M; i++) for (int j=i+1; j<M; j++) for (int k=j+1; k<M; k++) {
        bool ok = true;
        for (int h=1; h<24; h++) {
            array<int,3> a = {tr[h][i],tr[h][j],tr[h][k]};
            sort(a.begin(),a.end());
            if (a < array<int,3>{i,j,k}) { ok = false; break; }
        }
        if (!ok) continue;
        canonical++;
        array<Column,3> e = {E[i],E[j],E[k]};
        for (int r=0; r<4; r++) for (int h=0; h<r; h++)
            if (e[0][r]==e[0][h] && e[1][r]==e[1][h] && e[2][r]==e[2][h]) ok = false;
        if (!ok) { repeated++; continue; }
        Scalar a[4][7];
        int piv[4];
        auto fill_matrix = [&](int t) {
            for (int r=0; r<4; r++) {
                for (int l=0; l<3; l++) {
                    int b = e[l][r]*t%11;
                    a[r][2*l] = z[b];
                    a[r][2*l+1] = z[(11-b)%11];
                }
                a[r][6] = rhs;
            }
        };
        fill_matrix(1);
        if (rref(a,6,piv)<4) {
            // All 4x4 minors of the coefficient matrix have at most 24
            // signed root-of-unity terms. Test all cyclotomic conjugates.
            int R = 0, U = 0;
            for (int t = 1; t <= 10; t++) {
                fill_matrix(t);
                R = max(R,rref(a,6));
                U = max(U,rref(a,7));
            }
            check(R < 4, "exceptional auxiliary reduction");
            if (U < 4) low++; else invalid++;
            continue;
        }
        if (parallel(e)) { special++; continue; }
        if (certificate(a,piv)) pass++;
        else {
            if (fail++ < 10) printf("FAIL %d %d %d\n",code(e[0]),code(e[1]),code(e[2]));
        }
    }
    printf("canonical %d repeated %d low %d invalid %d special %d pass %d fail %d\n",
           canonical,repeated,low,invalid,special,pass,fail);
    check(canonical == 2066930 && repeated == 18215 && low == 215 &&
          invalid == 1275 && special == 1275 && pass == 2045950 && !fail,
          "unexpected count of certificates");
    return 0;
}
