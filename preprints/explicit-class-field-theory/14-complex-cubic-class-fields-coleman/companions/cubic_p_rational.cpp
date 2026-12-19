// g++ -O3 -std=c++17 cubic_p_rational.cpp -o /tmp/cubic_p_rational && /tmp/cubic_p_rational
// Trace test for theta^3+theta=1. The ramified prime 31 is treated separately in GP.
#include <cstdint>
#include <cstdio>
#include <vector>
using U = uint64_t;
using Wide = unsigned __int128;
constexpr U B = 1000000000;
int main() {
    std::vector<bool> composite(B + 1);
    U count[4]{};
    for (U p = 2; p <= B; ++p) {
        if (composite[p]) continue;
        for (U j = p*p; j <= B; j += p) composite[j] = true;
        if (p < 5 || p == 31) continue;
        U m = p*p;
        Wide mm = Wide(m)*m;   // 13*mm < 2*10^37 < 2^128
        // Q[X]/(X^3+X-1): a+bX+cX^2 = X^p (mod p^2).
        U a = 0, b = 1, c = 0, top = 1;
        while (2*top <= p) top *= 2;
        for (U bit = top/2; bit != 0; bit /= 2) {
            Wide x = a, y = b, z = c;
            a = (x*x + 2*y*z) % m;
            b = (2*mm + 2*x*y + z*z - 2*y*z) % m;
            c = (mm + 2*x*z + y*y - z*z) % m;
            if (p & bit) {
                U t = a >= c ? a-c : a+m-c;
                a = c; c = b; b = t;
            }
        }
        // Trace and second elementary symmetric function (the inverse trace, since norm 1).
        Wide x = a, y = b, z = c;
        U tr = (3*a + 2*m - 2*c) % m;
        U inv = (7*mm + 3*x*x + y*y + z*z - 4*x*z - 3*y*z) % m;
        if (tr % p || inv % p != 1) return 2;
        unsigned test = (tr == 0) + 2*(inv == 1);
        ++count[test];
        if (test) std::printf("%llu: %u\n", (unsigned long long)p, test);
    }
    for (int i = 0; i < 4; ++i) std::printf("condition %d count %llu\n", i, (unsigned long long)count[i]);
    if (count[0] != 50847529 || count[1] != 2 || count[2] || count[3]) return 3;
    std::puts("PASS simultaneous trace test through 1000000000");
    return 0;
}
