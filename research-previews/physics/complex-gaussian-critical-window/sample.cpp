// Independent positive-weight sampling of the exact marked-Rayleigh density.
#include <algorithm>
#include <cmath>
#include <cstddef>
#include <iomanip>
#include <iostream>
#include <random>
#include <stdexcept>
#include <vector>

struct Observation {
    long double total = 0;
    long double squares = 0;
    void add(long double x) { total += x; squares += x * x; }
    double mean(int m) const { return static_cast<double>(total / m); }
    double error(int m) const {
        return std::sqrt(static_cast<double>(std::max(0.0L, squares - total * total / m) /
                                             (m * static_cast<long double>(m - 1))));
    }
};

void benchmark(int n, int s, int m, int draws, std::mt19937_64& rng) {
    const int q = n - s;
    const int c = n - m;
    std::vector<double> y(q), uy(q), marks(2 * q), coefficient(c + 1);
    coefficient[1] = 1.0;
    for (int d = 1; d < c; ++d)
        coefficient[d + 1] = coefficient[d] * (2.0 * d - 1) / (2.0 * (d + 1));
    std::uniform_real_distribution<double> uniform(0.0, 1.0);
    std::normal_distribution<double> gaussian(0.0, std::sqrt(0.5));
    Observation mass, success;
    for (int sample = 0; sample < draws; ++sample) {
        for (int i = 0; i < q; ++i) {
            y[i] = std::sqrt(-std::log1p(-uniform(rng)));
            uy[i] = y[i] * uniform(rng);
            marks[2 * i] = y[i];
            marks[2 * i + 1] = uy[i];
        }
        auto upper = marks.begin() + (2 * c - 1);
        std::nth_element(marks.begin(), upper, marks.end());
        const double low = *std::max_element(marks.begin(), upper);
        const double gap = *upper - low;
        const double a = low + uniform(rng) * gap;
        int k = 0, j = 0;
        double S = 0, first = 0, second = 0;
        for (int i = 0; i < q; ++i) {
            if (y[i] <= a) {
                ++k;
            } else {
                const double r = y[i] - a;
                S += r;
                if (uy[i] <= a) {
                    ++j;
                    first += r;
                    second += r * r;
                }
            }
        }
        if (2 * k + j != 2 * c - 1 || j < 1 || S <= 0)
            throw std::runtime_error("invalid order-statistic count");
        const double x = gaussian(rng);
        const double u = std::sqrt(x * x + 4 * a * S);
        const double root_tau = x >= 0 ? (x + u) / (2 * a) : 2 * S / (u - x);
        const double tau = root_tau * root_tau;
        const double T = tau + q - k;
        const double B = (1 - j / T) * second + first * first / T;
        const double jacobian = 2 * std::sqrt(std::acos(-1.0)) * tau / u;
        const double weight = gap * 2 * a * a * coefficient[c - k] *
                             (T / tau) * (T / tau) * S * B * jacobian;
        mass.add(weight);
        success.add(tau >= s ? weight : 0);
    }
    std::cout << "n=" << n << " s=" << s << " m=" << m << " draws=" << draws
              << " mass=" << mass.mean(draws) << " se=" << mass.error(draws)
              << " success=" << success.mean(draws) << " se=" << success.error(draws)
              << '\n';
}

int main() {
    std::mt19937_64 rng(353689207);
    std::cout << std::fixed << std::setprecision(6);
    benchmark(32, 3, 8, 80000, rng);
    benchmark(256, 22, 64, 40000, rng);
    benchmark(4096, 354, 1024, 10000, rng);
}
