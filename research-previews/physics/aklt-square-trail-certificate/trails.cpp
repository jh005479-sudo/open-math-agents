// Independent finite-memory trail transfer for the spin-2 square-lattice AKLT comparison.
// C++17 with compiler support for signed __int128. All certificate comparisons are integers.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

using Int = std::int64_t;
using Wide = __int128;
constexpr Int denominator = std::lcm(std::lcm(5, 2883), 561);
constexpr Int revisit_weight = denominator / 5;
constexpr Int straight_weight = denominator / 2883 * 1000;
constexpr Int turn_weight = denominator / 561 * 200;
constexpr Int prefix_scale = 10000000000000000LL;
constexpr Int power_scale = 1000000000LL;

std::string decimal(Wide number) {
    if (number < 0) return "-" + decimal(-number);
    if (number == 0) return "0";
    std::string digits;
    while (number > 0) {
        digits.push_back(static_cast<char>('0' + number % 10));
        number /= 10;
    }
    std::reverse(digits.begin(), digits.end());
    return digits;
}

Int round_up(Wide numerator, Int divisor) {
    const Wide result = (numerator + divisor - 1) / divisor;
    if (result < 0 || result > std::numeric_limits<Int>::max())
        throw std::overflow_error("rounded trail weight");
    return static_cast<Int>(result);
}

int main(int argc, char** argv) {
    if (argc != 2) return 2;
    const std::string mode = argv[1];
    if (mode != "6" && mode != "14") return 2;
    const int m = mode == "6" ? 6 : 14;
    const Int gamma_num = m == 6 ? 2499 : 9703;
    const Int gamma_den = m == 6 ? 2500 : 10000;
    const int stride = 2*m + 5;
    const std::array<int, 4> step{1, stride, -1, -stride};
    const std::array<int, 3> turns{0, 1, 3};

    // Every legal walk can turn straight/left/right. Rotate its first move to east.
    std::vector<int> powers(m, 1);
    for (int i = 1; i < m; ++i) powers[i] = 3*powers[i-1];
    const int universe = powers[m-1];
    std::vector<int> index(universe, -1), positions(m+1), edges(m);
    std::vector<std::array<int, 3>> successors;
    std::vector<Int> prefix_weight;
    std::vector<bool> revisits_departure;
    std::vector<Wide> prefix_total(m+1, 0);
    prefix_total[0] = prefix_scale;
    const auto edge = [](int a, int b) {
        return 2*std::min(a, b) + (std::abs(a-b) != 1);
    };
    for (int code = 0; code < universe; ++code) {
        int direction = 0;
        positions[0] = (m+2)*(stride+1);
        bool legal = true;
        Int weight = round_up(Wide(prefix_scale)*(straight_weight+2*turn_weight), denominator);
        for (int i = 0; i < m; ++i) {
            if (i > 0) {
                const int digit = code / powers[m-1-i] % 3;
                const auto before = positions.begin() + i;
                const bool returning = std::find(positions.begin(), before, positions[i]) != before;
                const Int factor = returning ? revisit_weight : (digit ? turn_weight : straight_weight);
                weight = round_up(Wide(weight)*factor, denominator);
                direction = (direction + turns[digit]) % 4;
            }
            positions[i+1] = positions[i] + step[direction];
            edges[i] = edge(positions[i], positions[i+1]);
            if (std::find(edges.begin(), edges.begin()+i, edges[i]) != edges.begin()+i) {
                legal = false;
                break;
            }
            // Each partial turn word has exactly one zero-padded code, even if the
            // padding eventually creates an illegal history.
            if (code % powers[m-1-i] == 0) prefix_total[i+1] += weight;
        }
        if (!legal) continue;
        index[code] = static_cast<int>(successors.size());
        prefix_weight.push_back(weight);
        revisits_departure.push_back(
            std::find(positions.begin(), positions.begin()+m, positions[m]) != positions.begin()+m);
        std::array<int, 3> row{-1, -1, -1};
        for (int j = 0; j < 3; ++j) {
            const int end = positions[m] + step[(direction+turns[j])%4];
            if (std::find(edges.begin(), edges.end(), edge(positions[m], end)) == edges.end())
                row[j] = (code % powers[m-2])*3 + j;
        }
        successors.push_back(row);
    }
    int transitions = 0;
    for (auto& row : successors) {
        for (int& target : row) {
            if (target < 0) continue;
            target = index[target];
            if (target < 0) throw std::logic_error("missing successor");
            ++transitions;
        }
    }
    std::cout << "shape " << m << ' ' << successors.size() << ' ' << transitions << '\n';
    for (int n = 0; n < m; ++n)
        std::cout << "bound " << n << ' ' << decimal(prefix_total[n]) << ' ' << prefix_scale << '\n';

    // low/scale <= A^b 1 <= high/scale. A row can have zero mass.
    std::vector<std::uint32_t> low(successors.size(), power_scale), high(low);
    std::vector<std::uint32_t> next_low(low), next_high(low);
    for (int b = 0; b <= 180; ++b) {
        Wide total = 0, least_slack = Wide(1) << 126;
        for (std::size_t i = 0; i < low.size(); ++i) {
            Wide image_low = 0, image_high = 0;
            for (int k = 0; k < 3; ++k) {
                const int target = successors[i][k];
                if (target < 0) continue;
                const Int factor = revisits_departure[i] ? revisit_weight : (k ? turn_weight : straight_weight);
                image_low += Wide(factor) * low[target];
                image_high += Wide(factor) * high[target];
            }
            const Int upper = round_up(image_high, denominator);
            if (upper > std::numeric_limits<std::uint32_t>::max())
                throw std::overflow_error("power enclosure");
            next_low[i] = static_cast<std::uint32_t>(image_low / denominator);
            next_high[i] = static_cast<std::uint32_t>(upper);
            const Wide slack = Wide(gamma_num)*denominator*low[i] - Wide(gamma_den)*image_high;
            least_slack = std::min(least_slack, slack);
            total += Wide(prefix_weight[i])*high[i];
        }
        std::cout << "bound " << m+b << ' ' << decimal(total) << ' '
                  << decimal(Wide(prefix_scale)*power_scale) << '\n';
        if (least_slack >= 0) {
            std::cout << "verified " << b << ' ' << decimal(least_slack) << '\n';
            return 0;
        }
        low.swap(next_low);
        high.swap(next_high);
    }
    return 1;
}
