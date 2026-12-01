// Exhaust the full-affine-span supports of ranks 13--15 on three qubits.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

namespace {
using Mask = std::uint64_t;
using Map = std::array<unsigned char, 64>;
constexpr int form_count = 13888;
constexpr int words = (form_count + 63) / 64;
using FormBits = std::array<Mask, words>;
Mask point(int x) { return Mask{1} << x; }
int parity(int x) { return std::popcount(static_cast<unsigned>(x)) % 2; }
void require(bool ok, const char* msg) { if (!ok) throw std::runtime_error(msg); }

struct Search {
    std::array<Mask, 64> half{}; // positive half of the functional h
    Mask basis = 1;
    std::vector<Map> basis_group, forms;
    int m = 0;
    std::uint64_t prefixes = 0, weak_prefixes = 0, orbit_count = 0;
    std::uint64_t weak_total = 0, survivors = 0, pairs = 0;
    // Index bits are used only for sets of actual nondegenerate forms.
    static FormBits form_at[64][64];

    Search() {
        for (int i = 0; i < 6; ++i) basis |= point(1 << i);
        for (int h = 1; h < 64; ++h)
            for (int x = 0; x < 64; ++x)
                if (parity(h & x)) half[h] |= point(x);
        make_basis_group();
        make_forms();
    }

    void make_basis_group() {
        std::array<int,7> perm{0,1,2,4,8,16,32};
        do {
            Map t{};
            t[0] = static_cast<unsigned char>(perm[0]);
            for (int i = 0; i < 6; ++i)
                for (int x = 0; x < (1 << i); ++x)
                    t[x + (1 << i)] = t[x] ^ perm[0] ^ perm[i+1];
            basis_group.push_back(t);
        } while (std::next_permutation(perm.begin(), perm.end()));
        require(basis_group.size() == 5040, "affine basis group");
    }

    void make_forms() {
        for (int bits = 0; bits < (1 << 15); ++bits) {
            Map t{};
            int k = 0;
            for (int i = 0; i < 6; ++i)
                for (int j = i+1; j < 6; ++j, ++k)
                    if (bits & (1 << k)) {
                        t[1 << i] |= 1 << j;
                        t[1 << j] |= 1 << i;
                    }
            for (int i = 0; i < 6; ++i)
                for (int x = 1; x < (1 << i); ++x)
                    t[x + (1 << i)] = t[x] ^ t[1 << i];
            Mask image = 0;
            for (int y : t) image |= point(y);
            if (std::popcount(image) == 64) forms.push_back(t);
        }
        require(forms.size() == form_count, "nondegenerate forms");
        for (int f = 0; f < form_count; ++f)
            for (int v = 1; v < 64; ++v)
                form_at[v][forms[f][v]][f/64] |= point(f%64);
    }

    // Lexicographic order compares the increasing lists of extra point labels.
    // A lex-smaller image contains the first element of the symmetric difference.
    int canonical_stabilizer(Mask extra) const {
        int stabilizer = 0;
        for (const Map& g : basis_group) {
            Mask image = 0;
            for (Mask s = extra; s; s &= s-1)
                image |= point(g[std::countr_zero(s)]);
            Mask diff = image ^ extra;
            if (diff && ((diff & -diff) & image)) return 0;
            if (!diff) ++stabilizer;
        }
        return stabilizer;
    }

    // The logical support of a nonzero branch must have rank 4 or >=6. At
    // rank 4 its four representatives must sum to zero in the quotient.
    static bool valid_half(Mask labels, int v) {
        const int rank = std::popcount(labels);
        if (rank < 4 || rank == 5) return false;
        if (rank != 4) return true;
        int sum = 0;
        for (; labels; labels &= labels-1) sum ^= std::countr_zero(labels);
        return sum == 0 || sum == v;
    }

    FormBits filter_forms(Mask s) const {
        FormBits viable;
        viable.fill(~Mask{0});
        if constexpr (form_count % 64 != 0)
            viable.back() = point(form_count % 64) - 1;
        for (int v = 1; v < 64; ++v) {
            Mask quotient = 0;
            for (Mask a = s; a; a &= a-1) {
                int x = std::countr_zero(a);
                quotient |= point(std::min(x, x ^ v));
            }
            FormBits allowed{};
            for (int h = 1; h < 64; ++h) {
                if (parity(h & v)) continue;
                Mask b = quotient & half[h];
                if (!valid_half(b, v) || !valid_half(quotient ^ b, v)) continue;
                for (int j = 0; j < words; ++j) allowed[j] |= form_at[v][h][j];
            }
            Mask any = 0;
            for (int j = 0; j < words; ++j) {
                viable[j] &= allowed[j];
                any |= viable[j];
            }
            if (!any) break;
        }
        return viable;
    }

    static bool lagrangian_pair(Mask s, const Map& form) {
        std::vector<int> pts;
        for (int x = 0; x < 64; ++x) if (s & point(x)) pts.push_back(x);
        std::vector<Mask> spaces;
        for (int i = 0; i < int(pts.size()); ++i)
          for (int j = i+1; j < int(pts.size()); ++j)
            for (int k = j+1; k < int(pts.size()); ++k)
              for (int l = k+1; l < int(pts.size()); ++l) {
                const int a = pts[i], u = a^pts[j], v = a^pts[k], w = a^pts[l];
                if (u == (v^w) || parity(form[u] & v) || parity(form[v] & w) ||
                    parity(form[u] & w)) continue;
                Mask plane = 0;
                for (int x : {a,a^u,a^v,a^w,a^u^v,a^u^w,a^v^w,a^u^v^w})
                    plane |= point(x);
                if (plane & ~s) continue;
                for (Mask other : spaces) if ((plane | other) == s) return true;
                if (std::find(spaces.begin(), spaces.end(), plane) == spaces.end())
                    spaces.push_back(plane);
              }
        return false;
    }

    void check(Mask s) {
        ++prefixes;
        for (int h = 1; h < 64; ++h) {
            int n = std::popcount(s & half[h]);
            if (n < 4 || n > m-4) return;
        }
        ++weak_prefixes;
        int fix = canonical_stabilizer(s & ~basis);
        if (!fix) return;
        ++orbit_count;
        require(5040 % fix == 0, "orbit-stabilizer identity");
        weak_total += 5040 / fix;
        FormBits ok = filter_forms(s);
        bool any = false;
        for (int j = 0; j < words; ++j)
            for (Mask w = ok[j]; w; w &= w-1) {
                int f = 64*j + std::countr_zero(w);
                require(m == 15 && lagrangian_pair(s, forms[f]), "unclassified support");
                ++pairs;
                any = true;
            }
        survivors += any;
    }

    // For a lex-min support, the next chosen label is the minimum of its
    // orbit under permutations fixing the already chosen labels individually.
    // This pruning can retain duplicates. The full canonical test removes them.
    void extend(Mask s, int start, int left, const std::vector<int>& fixed) {
        if (!left) { check(s); return; }
        for (int x = start; x <= 64-left; ++x) {
            if (basis & point(x)) continue;
            bool minimal = true;
            std::vector<int> next;
            for (int g : fixed) {
                int y = basis_group[g][x];
                if (y < x) { minimal = false; break; }
                if (y == x) next.push_back(g);
            }
            if (minimal) extend(s | point(x), x+1, left-1, next);
        }
    }

    void run(int rank) {
        m = rank;
        prefixes = weak_prefixes = orbit_count = weak_total = survivors = pairs = 0;
        std::vector<int> fixed;
        for (int j = 0; j < int(basis_group.size()); ++j) fixed.push_back(j);
        extend(basis, 0, m-7, fixed);
        std::cout << "rank " << m << ": " << weak_total << " cardinality-valid supports, "
                  << orbit_count << " basis-group orbits, " << survivors
                  << " surviving representatives, " << pairs << " surviving forms\n";
        require(m == 15 ? (survivors == 2 && pairs == 336) : !survivors,
                "unexpected terminal count");
    }
};
FormBits Search::form_at[64][64];
}

int main() {
    Search search;
    for (int rank : {13,14,15}) search.run(rank);
}
