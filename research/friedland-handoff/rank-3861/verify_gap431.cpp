// Exact cyclic tangent check for complex tensors of format 10 by 431 by 3775.
// Build with: c++ -O2 -std=c++17 verify_gap431.cpp -o verify_gap431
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
constexpr int prime = 7723;
constexpr int marks = 3861;
constexpr int first = 10;
constexpr int middle = 431;
constexpr int third = 3775;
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
        orbit.powers[i] = residue(9 * orbit.powers[i - 1]);
        require(orbit.powers[i] != 1, "character order too small");
    }
    require(residue(9 * orbit.powers.back()) == 1, "character period mismatch");
    const std::array<int, first> alpha = {0,1,2,3,4,5,6,7,8,998};
    const std::array<int, 16> short_gap_indices =
        {48,62,87,108,150,175,177,188,193,194,228,279,294,300,346,401};
    std::array<int, middle> gaps;
    gaps.fill(9);
    for (int i : short_gap_indices) gaps[i] = 8;
    gaps[282] = 7;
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
    require(base.rank == 440 && base.kernel.size() == 9, "ordinary rank");
    for (const auto& v : base.kernel) {
        for (const auto& row : ordinary) {
            std::int64_t sum = 0;
            for (int d = 0; d < free_count; ++d) sum += row[d] * v[d];
            require(residue(sum) == 0, "ordinary left kernel");
        }
    }

    // In a packet of u groups, the first 44*u marks are private and
    // its final v marks are shared by every group with coefficient one.
    const auto check_packet = [&](int groups, int shared) {
        const int surplus = static_cast<int>(base.kernel.size());
        const int row_count = groups * surplus;
        const int column_count = shared * normal_dimension;
        Matrix transpose(column_count, Vector(row_count));
        for (int g = 0; g < groups; ++g) {
            for (int j = 0; j < shared; ++j) {
                for (int l = 0; l < normal_dimension; ++l) {
                    Vector common(free_count);
                    const int shift = ordinary_marks*g-ordinary_marks*groups-j;
                    for (int d = 0; d < free_count; ++d) {
                        common[d] = residue(orbit.phase(shift,orbit.colors[d]) * orbit.normal_basis[l][d]);
                    }
                    for (int k = 0; k < surplus; ++k) {
                        std::int64_t sum = 0;
                        for (int d = 0; d < free_count; ++d) sum += base.kernel[k][d] * common[d];
                        transpose[j*normal_dimension+l][g*surplus+k] = residue(sum);
                    }
                }
            }
        }
        auto reduced = eliminate(std::move(transpose),false);
        require(reduced.rank == column_count && reduced.pivot_minor != 0, "shared rank");
        return reduced;
    };
    const auto full = check_packet(10,9);
    const auto tail = check_packet(6,5);
    require(8*449 + 269 == marks && 8*10+6 == marks-third, "global packet counts");
    require(8*(10*base.rank+full.rank)+(6*base.rank+tail.rank) == marks*normal_dimension,
            "global normal rank");
    require(8*(449-10)+(269-6) == third, "third dimension");
    const int volume = first*middle*third;
    const int tangent = first+middle+third-2;
    require((marks-1)*tangent < volume && volume <= marks*tangent, "dimension count");
    std::cout << "{\"prime\":" << prime << ",\"primitiveRoot\":9,\"armRank\":439,"
              << "\"ordinaryRank\":" << base.rank << ",\"shared10x9Rank\":" << full.rank
              << ",\"shared10x9Minor\":" << full.pivot_minor
              << ",\"shared6x5Rank\":" << tail.rank << ",\"shared6x5Minor\":" << tail.pivot_minor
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
