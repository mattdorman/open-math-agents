// Exact cyclic tangent check for complex tensors of format 10 by 430 by 3766.
// Build with: c++ -O2 -std=c++17 verify_gap430.cpp -o verify_gap430
#include <algorithm>
#include <array>
#include <cstdint>
#include <exception>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
constexpr int prime = 3853;
constexpr int marks = 3852;
constexpr int first = 10;
constexpr int middle = 430;
constexpr int third = 3766;
constexpr int free_count = first * middle - marks;
constexpr int normal_dimension = 10;
constexpr int ordinary_marks = 44;
using Vector = std::vector<int>;
using Matrix = std::vector<Vector>;

void require(bool value, const char* message) {
    if (!value) throw std::runtime_error(message);
}

int residue(std::int64_t value) {
    value %= prime;
    return static_cast<int>(value < 0 ? value + prime : value);
}

int power(int x, int exponent) {
    int result = 1;
    for (; exponent; exponent >>= 1, x = residue(x * x)) {
        if (exponent & 1) result = residue(result * x);
    }
    return result;
}

struct Reduction {
    int rank;
    int pivot_minor;
    Matrix kernel;  // One basis vector per row, in order of the free columns.
};

Reduction eliminate(Matrix matrix, bool find_kernel) {
    const int rows = static_cast<int>(matrix.size());
    const int cols = static_cast<int>(matrix.front().size());
    Vector pivots;
    int minor = 1;
    for (int col = 0; col < cols && static_cast<int>(pivots.size()) < rows; ++col) {
        const int next = static_cast<int>(pivots.size());
        int src = next;
        while (src < rows && matrix[src][col] == 0) ++src;
        if (src == rows) continue;
        if (src != next) {
            matrix[src].swap(matrix[next]);
            minor = residue(-minor);
        }
        const int entry = matrix[next][col];
        minor = residue(minor * entry);
        const int inverse = power(entry, prime - 2);
        for (int j = col; j < cols; ++j) matrix[next][j] = residue(matrix[next][j] * inverse);
        for (int i = next + 1; i < rows; ++i) {
            const int multiple = matrix[i][col];
            if (!multiple) continue;
            matrix[i][col] = 0;
            for (int j = col + 1; j < cols; ++j) {
                matrix[i][j] = residue(matrix[i][j] - multiple * matrix[next][j]);
            }
        }
        pivots.push_back(col);
    }
    Matrix kernel;
    const int rank = static_cast<int>(pivots.size());
    if (find_kernel) {
        std::vector<bool> used(cols, false);
        for (int col : pivots) used[col] = true;
        for (int col = 0; col < cols; ++col) {
            if (used[col]) continue;
            Vector v(cols);
            v[col] = 1;
            for (int i = rank - 1; i >= 0; --i) {
                const int pivot = pivots[i];
                std::int64_t sum = 0;
                for (int j = pivot + 1; j < cols; ++j) sum += matrix[i][j] * v[j];
                v[pivot] = residue(-sum);
            }
            kernel.push_back(std::move(v));
        }
    }
    return {rank, minor, std::move(kernel)};
}

struct Orbit {
    Vector colors;                 // Colors of free cells.
    Matrix normal_basis;           // Each row has one entry for each free cell.
    std::array<int, marks> powers;

    int phase(int time, int color) const {
        const int index = ((time % marks + marks) % marks) * color % marks;
        return powers[index];
    }
};

Orbit make_orbit() {
    for (int i = 2; i * i <= prime; ++i) require(prime % i != 0, "modulus is composite");
    Orbit orbit;
    orbit.powers[0] = 1;
    for (int i = 1; i < marks; ++i) {
        orbit.powers[i] = residue(2 * orbit.powers[i - 1]);
        require(orbit.powers[i] != 1, "character order too small");
    }
    require(residue(2 * orbit.powers.back()) == 1, "character period mismatch");
    const std::array<int, first> alpha = {0,1,2,3,4,5,6,7,8,2690};
    const std::array<int, 19> short_gap_indices =
        {5,9,118,148,157,221,224,249,294,311,313,319,341,359,370,375,377,392,421};
    std::array<int, middle> gaps;
    gaps.fill(9);
    for (int i : short_gap_indices) gaps[i] = 8;
    gaps[246] = 10;
    require(std::accumulate(gaps.begin(),gaps.end(),0) == marks, "cyclic gaps");
    std::array<int, middle> beta{};
    for (int j = 1; j < middle; ++j) beta[j] = beta[j - 1] + gaps[j - 1];

    // A Fourier row for each color forces the sum of the physical cell values
    // of that color to vanish. Within each class, all cells except the pivot
    // independently specify a matrix in the common annihilator.
    std::array<int, marks> pivot;
    pivot.fill(-1);
    Matrix arms(first + middle,Vector(free_count));
    for (int i = 0; i < first; ++i) {
        for (int j = 0; j < middle; ++j) {
            const int color = (alpha[i] + beta[j]) % marks;
            const int cell = middle * i + j;
            if (pivot[color] < 0) {
                pivot[color] = cell;
                continue;
            }
            const auto d = orbit.colors.size();
            require(d < free_count, "too many free cells");
            orbit.colors.push_back(color);
            const int pivot_i = pivot[color] / middle;
            const int pivot_j = pivot[color] % middle;
            ++arms[i][d];
            --arms[pivot_i][d];
            ++arms[first + j][d];
            --arms[first + pivot_j][d];
        }
    }
    require(std::all_of(pivot.begin(),pivot.end(),[](int i){return i >= 0;}), "missing color");
    require(orbit.colors.size() == free_count, "free-cell count");
    for (auto& row : arms) for (int& v : row) v = residue(v);
    auto result = eliminate(arms,true);
    require(result.rank == free_count - normal_dimension, "identity arm rank");
    orbit.normal_basis = std::move(result.kernel);
    for (const auto& v : orbit.normal_basis) {
        for (const auto& row : arms) {
            std::int64_t sum = 0;
            for (int d = 0; d < free_count; ++d) sum += v[d] * row[d];
            require(residue(sum) == 0, "identity arm kernel");
        }
    }
    return orbit;
}

void check() {
    const Orbit orbit = make_orbit();
    // The transpose of the ordinary column matrix for point indices 0..43.
    Matrix ordinary(ordinary_marks * normal_dimension,Vector(free_count));
    for (int t = 0; t < ordinary_marks; ++t) {
        for (int l = 0; l < normal_dimension; ++l) {
            for (int d = 0; d < free_count; ++d) {
                ordinary[normal_dimension * t + l][d] =
                    residue(orbit.phase(-t,orbit.colors[d]) * orbit.normal_basis[l][d]);
            }
        }
    }
    auto base = eliminate(ordinary,true);
    require(base.rank == 440 && base.kernel.size() == 8, "ordinary rank");
    for (const auto& v : base.kernel) {
        for (const auto& row : ordinary) {
            std::int64_t sum = 0;
            for (int d = 0; d < free_count; ++d) sum += row[d] * v[d];
            require(residue(sum) == 0, "ordinary left kernel");
        }
    }

    // Five groups of 44 private marks and four shared marks. For each group's
    // common 8-dimensional quotient, twist away its 44*g character shift.
    constexpr int groups = 5, shared = 4, leftover = 8;
    Matrix projected(groups * leftover,Vector(shared * normal_dimension));
    for (int g = 0; g < groups; ++g) {
        for (int j = 0; j < shared; ++j) {
            for (int l = 0; l < normal_dimension; ++l) {
                Vector common(free_count);
                for (int d = 0; d < free_count; ++d) {
                    const int phase = orbit.phase(44*g-220-j,orbit.colors[d]);
                    common[d] = residue(phase * orbit.normal_basis[l][d]);
                }
                for (int k = 0; k < leftover; ++k) {
                    std::int64_t sum = 0;
                    for (int d = 0; d < free_count; ++d) sum += base.kernel[k][d] * common[d];
                    projected[g*leftover+k][j*normal_dimension+l] = residue(sum);
                }
            }
        }
    }
    auto residual = eliminate(std::move(projected),false);
    require(residual.rank == 40 && residual.pivot_minor != 0, "shared rank");
    require(17*224 + 44 == marks && 17*5+1 == marks-third, "global packet counts");
    require(17*(5*base.rank+residual.rank)+base.rank == marks*normal_dimension,
            "global normal rank");
    require(17*(224-5)+(44-1) == third, "third dimension");
    const int volume = first*middle*third;
    const int tangent = first+middle+third-2;
    require((marks-1)*tangent < volume && volume <= marks*tangent, "dimension count");
    std::cout << "{\"prime\":" << prime << ",\"primitiveRoot\":2,\"armRank\":438,"
              << "\"ordinaryRank\":" << base.rank << ",\"sharedRank\":" << residual.rank
              << ",\"sharedMinor\":" << residual.pivot_minor
              << ",\"globalNormalRank\":" << marks*normal_dimension
              << ",\"genericRank\":" << marks << "}\n";
}
} // namespace

int main() {
    try {
        check();
        return 0;
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
