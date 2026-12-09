// Exact tangent-rank certificate for complex 10 by 430 by 3766 tensors.
// Compile with c++ -std=c++17 -O2 verify_direct.cpp -o verify_direct.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

namespace {
constexpr int prime = 3853, points = 3852, a = 10, b = 430;
constexpr int quotient = 448, normal = 10, ordinary = 44, groups = 5, shared = 4;
using Row = std::vector<int>;
using Matrix = std::vector<Row>;

void require(bool test, const char* reason) {
    if (!test) throw std::runtime_error(reason);
}

int mod(int value) {
    int z = value % prime;
    return z < 0 ? z + prime : z;
}

int power(int base, int exponent) {
    int out = 1;
    while (exponent) {
        if (exponent % 2) out = mod(out * base);
        base = mod(base * base);
        exponent /= 2;
    }
    return out;
}

struct Elimination {
    Row pivots;
    int pivot_product = 1;
};

Elimination eliminate(Matrix& rows, bool reduced) {
    Elimination answer;
    int height = static_cast<int>(rows.size());
    int width = static_cast<int>(rows.front().size());
    for (int j = 0; j < width && static_cast<int>(answer.pivots.size()) < height; ++j) {
        const int used = static_cast<int>(answer.pivots.size());
        int row = used;
        while (row < height && rows[row][j] == 0) ++row;
        if (row == height) continue;
        if (row != used) {
            std::swap(rows[used], rows[row]);
            answer.pivot_product = mod(-answer.pivot_product);
        }
        const int lead = rows[used][j];
        answer.pivot_product = mod(answer.pivot_product * lead);
        const int inverse = power(lead, prime - 2);
        for (int k = j; k < width; ++k) rows[used][k] = mod(rows[used][k] * inverse);
        for (int i = reduced ? 0 : used + 1; i < height; ++i) {
            if (i == used || rows[i][j] == 0) continue;
            const int multiple = rows[i][j];
            rows[i][j] = 0;
            for (int k = j + 1; k < width; ++k) {
                rows[i][k] = mod(rows[i][k] - multiple * rows[used][k]);
            }
        }
        answer.pivots.push_back(j);
    }
    return answer;
}

struct FreeCell {
    int row, col, pivot_row, pivot_col, color;
};

} // namespace

int main() {
    for (int i = 2; i * i <= prime; ++i) require(prime % i != 0, "field");
    Row roots(points);
    std::vector<bool> seen(prime);
    int v = 1;
    for (int i = 0; i < points; ++i) {
        require(v && !seen[v], "primitive root");
        roots[i] = v;
        seen[v] = true;
        v = mod(2 * v);
    }
    require(v == 1, "period");

    const Row alpha{0,1,2,3,4,5,6,7,8,2690};
    Row gaps(b, 9), beta(b);
    for (int index : {5,9,118,148,157,221,224,249,294,311,313,319,341,359,370,375,377,392,421}) {
        --gaps[index];
    }
    ++gaps[246];
    for (int j = 1; j < b; ++j) beta[j] = beta[j-1] + gaps[j-1];
    require(beta.back() + gaps.back() == points, "gap sum");

    std::array<int, points> first;
    first.fill(-1);
    std::vector<FreeCell> free;
    for (int i = 0; i < a; ++i) for (int j = 0; j < b; ++j) {
        const int color = (alpha[i] + beta[j]) % points;
        if (first[color] < 0) first[color] = i*b+j;
        else free.push_back({i,j,first[color]/b,first[color]%b,color});
    }
    require(std::find(first.begin(), first.end(), -1) == first.end(), "missing character");
    require(free.size() == quotient, "common quotient size");

    Matrix arms(a+b, Row(quotient));
    for (int f = 0; f < quotient; ++f) {
        const auto& cell = free[f];
        ++arms[cell.row][f];
        --arms[cell.pivot_row][f];
        ++arms[a+cell.col][f];
        --arms[a+cell.pivot_col][f];
    }
    for (auto& row : arms) for (auto& entry : row) entry = mod(entry);
    const auto system = eliminate(arms, true);
    require(system.pivots.size() == a+b-2, "arm rank");
    Row parameters;
    for (int k = 0; k < quotient; ++k)
        if (!std::binary_search(system.pivots.begin(), system.pivots.end(), k)) parameters.push_back(k);
    require(parameters.size() == normal, "normal dimension");
    std::vector<std::array<int,normal>> basis(quotient);
    for (int l = 0; l < normal; ++l) {
        basis[parameters[l]][l] = 1;
        for (int i = 0; i < static_cast<int>(system.pivots.size()); ++i)
            basis[system.pivots[i]][l] = mod(-arms[i][parameters[l]]);
    }

    // Check the unscaled row- and column-arm contractions at every physical mark.
    // Each free entry has its negative at the chosen pivot of its own color.
    Matrix checks(a+b, Row(normal));
    for (int t = 0; t < points; ++t) {
        for (auto& row : checks) std::fill(row.begin(), row.end(), 0);
        Row x(a), y(b);
        for (int i = 0; i < a; ++i) x[i] = roots[t*alpha[i] % points];
        for (int j = 0; j < b; ++j) y[j] = roots[t*beta[j] % points];
        for (int f = 0; f < quotient; ++f) {
            const auto& cell = free[f];
            const int char_index = t*cell.color % points;
            require(mod(x[cell.row]*y[cell.col]) == roots[char_index] &&
                    mod(x[cell.pivot_row]*y[cell.pivot_col]) == roots[char_index], "physical color");
            const int scale = roots[(points-char_index) % points];
            for (int l = 0; l < normal; ++l) {
                if (!basis[f][l]) continue;
                const int z = mod(basis[f][l] * scale);
                auto adjust = [&](int row, int amount) { checks[row][l] = mod(checks[row][l] + amount); };
                adjust(cell.row, z*y[cell.col]);
                adjust(cell.pivot_row, -z*y[cell.pivot_col]);
                adjust(a+cell.col, z*x[cell.row]);
                adjust(a+cell.pivot_col, -z*x[cell.pivot_row]);
            }
        }
        for (const auto& row : checks)
            require(std::all_of(row.begin(), row.end(), [](int z){return z==0;}), "physical arm");
    }

    // Build the whole coupled matrix directly, using this program's own normal basis.
    const int block = ordinary*groups+shared;
    Matrix coupled(groups*quotient, Row(block*normal));
    for (int t = 0; t < block; ++t) {
        for (int f = 0; f < quotient; ++f) {
            const int scale = roots[(points-t*free[f].color % points) % points];
            for (int l = 0; l < normal; ++l) {
                const int z = mod(scale*basis[f][l]);
                if (t < groups*ordinary) coupled[(t/ordinary)*quotient+f][t*normal+l] = z;
                else for (int g=0; g<groups; ++g) coupled[g*quotient+f][t*normal+l] = z;
            }
        }
    }
    Matrix last(quotient, Row(ordinary*normal));
    for (int f=0; f<quotient; ++f) std::copy_n(coupled[f].begin(), ordinary*normal, last[f].begin());
    require(eliminate(last, false).pivots.size() == ordinary*normal, "last packet");
    const auto full = eliminate(coupled, false);
    require(groups*quotient == block*normal && static_cast<int>(full.pivots.size()) == block*normal, "packet");
    constexpr int packets = 17, relations = packets*groups+1;
    require(packets*block+ordinary == points && points-relations == 3766, "assembly");
    std::cout << "field=" << prime << " characters=" << points << " identity_arm_rank=" << system.pivots.size()
              << " physical_marks_checked=" << points << "\n";
    std::cout << "direct_packet_rank=" << full.pivots.size() << " determinant_mod_3853="
              << full.pivot_product << " last_packet_rank=" << ordinary*normal << "\n";
    std::cout << "coupled_rank=" << packets*full.pivots.size()+ordinary*normal
              << " coupled_rows=" << relations*quotient << " third_dimension=" << points-relations << "\n";
    return 0;
}
