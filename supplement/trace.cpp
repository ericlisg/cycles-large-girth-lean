// Edge inclusion-exclusion in the incidence graph of the Fano plane.
// Build with a C++17 compiler supporting __int128 (Clang or GCC).
#include <cstdint>
#include <iostream>
using Int = std::int64_t;

struct Matrix { Int a[7][7]{}; };

Matrix multiply(const Matrix& b, const Matrix& c) {
    Matrix d;
    // Both arguments are powers of the same symmetric matrix.
    for (int i = 0; i < 7; ++i) for (int j = 0; j <= i; ++j) {
        Int x = 0;
        for (int k = 0; k < 7; ++k) x += b.a[i][k] * c.a[j][k];
        d.a[i][j] = d.a[j][i] = x;
    }
    return d;
}

int main() {
    // Points and linear forms are the nonzero binary triples.
    int point[21], line[21], n = 0;
    for (int x = 1; x <= 7; ++x) for (int y = 1; y <= 7; ++y)
        if (__builtin_parity(x & y) == 0) {
            point[n] = x - 1;
            line[n++] = y - 1;
        }
    if (n != 21) return 1;
    __int128 answer = 0;
    for (unsigned mask = 0; mask < (1u << n); ++mask) {
        // Row bitsets of the surviving incidence matrix B.
        unsigned rows[7]{};
        for (unsigned u = mask; u; u &= u - 1) {
            int i = __builtin_ctz(u);
            rows[point[i]] |= 1u << line[i];
        }
        Matrix m;
        for (int i = 0; i < 7; ++i) for (int j = 0; j <= i; ++j)
            m.a[i][j] = m.a[j][i] = __builtin_popcount(rows[i] & rows[j]);
        // m = BB^T. The trace of m^14 is the sum of squared entries of m^7.
        auto m2 = multiply(m, m);
        auto m3 = multiply(m2, m);
        auto m4 = multiply(m2, m2);
        auto m7 = multiply(m3, m4);
        Int t = 0;
        for (auto& row : m7.a) for (Int x : row) t += x*x;
        answer += ((__builtin_popcount(mask) & 1) ? 2*t : -2*t);
    }
    if (answer <= 0 || answer > (Int(1) << 55) || answer % 168 != 0) return 1;
    std::cout << "Covering walks: " << Int(answer) << "\n"
              << "Coefficient: " << Int(answer / 168) << "\n";
}
