#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>

template<int N> class Enumeration {
    using Rows = std::array<unsigned char, N>;
    std::array<std::uint64_t, 1 << N> expanded{};
    std::array<std::uint64_t, 82> histogram{};
    std::uint64_t representatives = 0;
    Rows rows{};

    Rows transpose(const Rows& current) const {
        std::uint64_t columns = 0;
        for (auto row : current) columns = (columns << 1) | expanded[row];
        Rows result{};
        for (int c = 0; c < N; ++c) result[c] = (columns >> (8 * c)) & ((1 << N) - 1);
        return result;
    }
    void visit(unsigned weight) {
        ++representatives;
        Rows current = rows;
        for (unsigned t = 1; t <= 81; ++t) {
            Rows other = transpose(current);
            if (std::is_sorted(other.begin(), other.end())) {
                histogram[t] += weight;
                return;
            }
            std::sort(other.begin(), other.end());
            current = other;
        }
        std::abort();
    }
    void extend(int used, int minimum, unsigned multiplicity, unsigned weight) {
        if (used == N) { visit(weight); return; }
        for (int value = minimum; value < (1 << N); ++value) {
            unsigned copies = value == minimum ? multiplicity + 1 : 1;
            rows[used] = value;
            extend(used + 1, value, copies, weight * (used + 1) / copies);
        }
    }
public:
    void run() {
        for (int w = 0; w < (1 << N); ++w)
            for (int c = 0; c < N; ++c)
                if (w & (1 << (N - 1 - c))) expanded[w] |= std::uint64_t(1) << (8*c);
        extend(0, 0, 0, 1);
        std::uint64_t sum = 0, mass = 0;
        for (unsigned t = 1; t < histogram.size(); ++t) {
            if (histogram[t]) std::cout << N << " " << t << " " << histogram[t] << "\n";
            mass += histogram[t];
            sum += t * histogram[t];
        }
        if (mass != (std::uint64_t(1) << (N*N))) std::abort();
        auto g = std::gcd(sum, mass);
        std::cout << N << " mean " << sum / g << "/" << mass / g
                  << " sorted_row_multisets " << representatives << std::endl;
    }
};
int main(int argc, char** argv) {
    Enumeration<1>().run(); Enumeration<2>().run(); Enumeration<3>().run();
    Enumeration<4>().run(); Enumeration<5>().run();
    if (argc == 2 && argv[1][0] == '6') Enumeration<6>().run();
}
