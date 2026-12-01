// Exhaust all normalized 12-point full-affine-span supports in F_2^6.
// No group-orbit compression: each surviving support meets every alternating form.
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using Mask = std::uint64_t;
using Form = std::array<unsigned char, 64>;
constexpr Mask one = 1;

void require(bool condition, const char* explanation) {
    if (!condition) throw std::runtime_error(explanation);
}
int count(Mask bits) { return static_cast<int>(std::bitset<64>(bits).count()); }
Mask point(int x) { return one << x; }

std::vector<Mask> candidate_supports() {
    // Send an affine basis of seven points to {0, e_0, ..., e_5}.
    Mask basis = point(0);
    for (int i = 0; i < 6; ++i) basis |= point(1 << i);
    std::vector<Mask> extra;
    for (int x = 0; x < 64; ++x)
        if (!(basis & point(x))) extra.push_back(point(x));
    std::array<Mask, 63> positive{};
    for (int h = 1; h < 64; ++h)
        for (int x = 0; x < 64; ++x)
            if (count(h & x) % 2) positive[h-1] |= point(x);

    std::size_t examined = 0;
    std::vector<Mask> out;
    for (int a = 0; a < 53; ++a)
      for (int b = a+1; b < 54; ++b)
        for (int c = b+1; c < 55; ++c)
          for (int d = c+1; d < 56; ++d)
            for (int e = d+1; e < 57; ++e) {
                ++examined;
                Mask s = basis | extra[a] | extra[b] | extra[c] | extra[d] | extra[e];
                bool ok = true;
                for (Mask h : positive) {
                    const int n = count(s & h);
                    if (n < 4 || n > 8) { ok = false; break; }
                }
                if (ok) out.push_back(s);
            }
    require(examined == 4187106 && out.size() == 1050, "support count mismatch");
    std::cout << examined << " normalized supports; " << out.size()
              << " meet all hyperplane cardinality bounds\n";
    return out;
}

std::vector<Form> alternating_forms() {
    // An alternating 6x6 matrix in characteristic two is symmetric with zero
    // diagonal. Its 15 upper-triangular bits determine the complete matrix.
    std::vector<Form> out;
    for (int mask = 0; mask < (1 << 15); ++mask) {
        Form map{};
        int bit = 0;
        for (int i = 0; i < 6; ++i)
            for (int j = i+1; j < 6; ++j, ++bit)
                if (mask & (1 << bit)) {
                    map[1 << i] |= static_cast<unsigned char>(1 << j);
                    map[1 << j] |= static_cast<unsigned char>(1 << i);
                }
        for (int i = 0; i < 6; ++i)
            for (int k = 1; k < (1 << i); ++k)
                map[k+(1 << i)] = map[k] ^ map[1 << i];
        Mask image = 0;
        for (int h : map) image |= point(h);
        if (count(image) == 64) out.push_back(map);
    }
    require(out.size() == 13888, "nondegenerate-form count mismatch");
    return out;
}

std::size_t compatible_forms(Mask support, const std::vector<Form>& forms) {
    // v is the measured Pauli direction and h represents [v, .] in the
    // normalized coordinates. Pair members x and x^v have the same syndrome.
    std::array<std::array<bool, 64>, 64> allowed{};
    std::vector<int> points;
    for (int x = 0; x < 64; ++x)
        if (support & point(x)) points.push_back(x);
    for (int v = 1; v < 64; ++v) {
        for (int h = 1; h < 64; ++h) {
            if (count(h & v) % 2) continue;
            std::array<Mask, 2> logical{};
            for (int x : points)
                logical[count(x & h) % 2] |= point(std::min(x, x ^ v));
            bool ok = true;
            for (Mask block : logical) {
                const int rank = count(block);
                if (rank < 4 || rank == 5) { ok = false; break; }
                if (rank == 4) {
                    int sum = 0;
                    for (int x = 0; x < 64; ++x)
                        if (block & point(x)) sum ^= x;
                    // Four logical points on an affine plane sum to zero
                    // modulo <v>. Translation by the syndrome representative
                    // occurs four times and hence does not affect this test.
                    if (sum != 0 && sum != v) { ok = false; break; }
                }
            }
            allowed[v][h] = ok;
        }
    }
    std::size_t remaining = 0;
    for (const Form& form : forms) {
        bool ok = true;
        for (int v = 1; v < 64; ++v)
            if (!allowed[v][form[v]]) { ok = false; break; }
        if (ok) ++remaining;
    }
    return remaining;
}

int main() {
    const auto supports = candidate_supports();
    const auto forms = alternating_forms();
    std::size_t remaining = 0;
    for (Mask s : supports) remaining += compatible_forms(s, forms);
    std::cout << forms.size() << " nondegenerate forms; "
              << supports.size() * forms.size() << " support/form pairs; "
              << remaining << " satisfy all necessary logical conditions\n";
    require(remaining == 0, "unexcluded full-span rank-12 support");
}
