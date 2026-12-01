// Independent integer enclosure for the short returns in Aronow--Lopatto (7.4), Table C.1.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>

using Wide = __int128;
constexpr int max_length = 20;
constexpr int side = 2*max_length+9, area = side*side;
constexpr Wide scale = Wide(10000000000LL)*10000000000LL;
constexpr std::array<int, 4> steps{1, side, -1, -side};
struct Visit {
    int kappa;
    bool straight;
    int order;
};
struct Total {
    std::uint64_t count = 0;
    Wide low = 0, high = 0;
};

struct Search {
    int center = side*(side/2)+side/2, start = center-1, target;
    std::array<int, area> departures{};
    std::array<bool, 2*area> used{};
    std::array<Visit, max_length> first{};
    std::array<std::uint64_t, max_length+1> power3{}, power5{};
    std::array<Total, max_length+1> totals{};

    explicit Search(bool diagonal) : target(center+(diagonal ? side : 1)) {
        power3[0] = power5[0] = 1;
        for (int k = 1; k <= max_length; ++k) {
            power3[k] = 3*power3[k-1];
            power5[k] = 5*power5[k-1];
        }
    }
    int distance(int v) const {
        return std::abs(v%side - target%side) + std::abs(v/side - target/side);
    }
    int coefficient(int v, int arrival, int direction) const {
        // kappa in units of 1/600. The two opposite neighbors are collinear.
        int sum = 0;
        for (int a = 0; a < 4; ++a) {
            for (int b = a+1; b < 4; ++b) {
                if (a == arrival || b == arrival) continue;
                const int x = v+steps[a], y = v+steps[b];
                if (x == center || y == center || departures[x] >= 2 || departures[y] >= 2)
                    continue;
                const bool diagonal = b-a != 2;
                if (a == direction || b == direction) sum += diagonal ? 270 : 216;
                else sum += diagonal ? 125 : 100;
            }
        }
        return sum;
    }
    void record(int length, int count_first) {
        auto sorted = first;
        std::sort(sorted.begin(), sorted.begin()+count_first, [](const Visit& a, const Visit& b) {
            // (1-c)/kappa, with zero kappa placed last. Break ties chronologically.
            if (a.kappa == 0 || b.kappa == 0) {
                if (a.kappa != b.kappa) return b.kappa == 0;
                return a.order < b.order;
            }
            const int left = (a.straight ? 39 : 65)*b.kappa;
            const int right = (b.straight ? 39 : 65)*a.kappa;
            return left == right ? a.order < b.order : left < right;
        });
        Wide product_low = scale, product_high = scale, sum_low = 0, sum_high = 0;
        for (int i = 0; i < count_first; ++i) {
            const Visit k = sorted[i];
            const int num = k.straight ? 1000 : 200, den = k.straight ? 961 : 187;
            product_low = product_low*num/den;
            product_high = (product_high*num+den-1)/den;
            sum_low += k.kappa*product_low;
            sum_high += k.kappa*product_high;
        }
        const Wide denominator = Wide(600)*power3[count_first]*power5[length-count_first];
        Total& total = totals[length];
        ++total.count;
        total.low += sum_low/denominator;
        total.high += (sum_high+denominator-1)/denominator;
    }
    void explore(int v, int incoming, int length, int count_first) {
        if (v == target) {
            record(length, count_first);
            return;
        }
        if (length == max_length || length+distance(v) > max_length) return;
        const bool first_visit = departures[v] == 0;
        for (int direction = 0; direction < 4; ++direction) {
            const int x = v+steps[direction];
            if (x == center || length+1+distance(x) > max_length) continue;
            const int bond = 2*std::min(x, v) + direction%2;
            if (used[bond]) continue;
            if (first_visit)
                first[count_first] = {coefficient(v, (incoming+2)%4, direction),
                                      direction == incoming, length};
            used[bond] = true;
            ++departures[v];
            explore(x, direction, length+1, count_first+int(first_visit));
            --departures[v];
            used[bond] = false;
        }
    }
};

std::string digits(Wide number) {
    if (number == 0) return "0";
    std::string result;
    while (number > 0) {
        result.push_back(static_cast<char>('0' + number%10));
        number /= 10;
    }
    std::reverse(result.begin(), result.end());
    return result;
}

int main() {
    for (int t = 0; t < 2; ++t) {
        Search search(t != 0);
        search.explore(search.start, 2, 0, 0);  // Arrival at (-1,0) from the forbidden center (0,0).
        Wide low = 0, high = 0;
        std::uint64_t count = 0;
        for (int n = 1; n <= max_length; ++n) {
            const Total& term = search.totals[n];
            if (term.count)
                std::cout << t << " length " << n << ' ' << term.count << ' '
                          << digits(term.low) << ' ' << digits(term.high) << '\n';
            low += term.low;
            high += term.high;
            count += term.count;
        }
        std::cout << t << " total " << count << ' ' << digits(low) << ' ' << digits(high)
                  << ' ' << digits(scale) << '\n';
        const int limit = t == 0 ? 582353 : 823644;
        if ((limit-1)*scale >= 1000000*low || 1000000*high > limit*scale)
            throw std::runtime_error("short mass leaves the Table C.1 rounding cell");
    }
}
