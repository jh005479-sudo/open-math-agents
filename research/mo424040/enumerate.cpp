// C++17 reference enumerator for A354208 and A355089. Only the standard library is needed.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

using Integer = std::uint64_t;
struct Row { Integer key, paths; };
struct State { int height; Integer marked, other; };
constexpr std::size_t row_budget = 205ULL * 1024 * 1024;

Integer checked_sum(Integer left, Integer right) {
    if (right > std::numeric_limits<Integer>::max() - left)
        throw std::overflow_error("path count exceeds uint64_t");
    return left + right;
}

Integer checked_product(Integer left, Integer right) {
    if (right && left > std::numeric_limits<Integer>::max() / right)
        throw std::overflow_error("path product exceeds uint64_t");
    return left * right;
}

Integer encode(int height, Integer marked, Integer other) {
    if (marked > other) std::swap(marked, other);
    return (Integer(1) << (2 * height)) | (marked << height) | other;
}

State decode(Integer key) {
    int height = 0;
    for (Integer x = key; x >= 4; x /= 4) ++height;
    Integer mask = (Integer(1) << height) - 1;
    return {height, (key >> height) & mask, key & mask};
}

Integer reflect(int height, Integer bits, bool complement) {
    Integer result = 0;
    for (int i = 0; i < height; ++i) {
        result = 2 * result + (bits & 1);
        bits >>= 1;
    }
    return complement ? result ^ ((Integer(1) << height) - 1) : result;
}

template<class Emit>
void successors(State state, Integer parity, bool opposite, Emit emit) {
    auto [height, marked, other] = state;
    Integer top = parity << height;
    emit(State{height + 1, marked + top, other + top});
    if (height == 0) {
        if (!opposite) emit(state);
        return;
    }
    Integer wanted = parity ^ opposite;
    bool take_marked = (marked & 1) == wanted;
    bool take_other = (other & 1) == wanted;
    if (take_marked) emit(State{height, (marked + top) / 2, other});
    if (take_other) emit(State{height, marked, (other + top) / 2});
    if (take_marked && take_other) emit(State{height - 1, marked / 2, other / 2});
}

Integer join_term(const std::vector<Row>& right, Integer paths, State end, bool complement) {
    auto [height, marked, other] = end;
    Integer key = encode(height, reflect(height, marked, complement), reflect(height, other, complement));
    auto found = std::lower_bound(right.begin(), right.end(), key,
        [](Row row, Integer candidate) { return row.key < candidate; });
    if (found == right.end() || found->key != key) return 0;
    Integer extensions = found->paths;
    if (marked != other) {
        if (extensions % 2) throw std::logic_error("unequal queue orbit has odd multiplicity");
        extensions /= 2;
    }
    return checked_product(paths, extensions);
}

Integer join(const std::vector<Row>& left, const std::vector<Row>& right, bool complement) {
    Integer result = 0;
    for (Row row : left)
        result = checked_sum(result, join_term(right, row.paths, decode(row.key), complement));
    return result;
}

Integer odd_middle(const std::vector<Row>& layer, Integer parity, bool opposite) {
    Integer result = 0;
    for (Row row : layer)
        successors(decode(row.key), parity, opposite, [&](State state) {
            result = checked_sum(result, join_term(layer, row.paths, state, opposite));
        });
    return result;
}

bool advance(const std::vector<Row>& layer, Integer parity, bool opposite, std::vector<Row>& next) {
    std::size_t edge_count = 0;
    for (Row row : layer)
        successors(decode(row.key), parity, opposite, [&](State) { ++edge_count; });
    if (layer.capacity() + edge_count > row_budget / sizeof(Row)) return false;
    next.reserve(edge_count);
    for (Row row : layer)
        successors(decode(row.key), parity, opposite, [&](State state) {
            next.push_back({encode(state.height, state.marked, state.other), row.paths});
        });
    std::sort(next.begin(), next.end(), [](Row x, Row y) { return x.key < y.key; });
    std::size_t write = 0;
    for (Row row : next) {
        if (write && next[write - 1].key == row.key)
            next[write - 1].paths = checked_sum(next[write - 1].paths, row.paths);
        else
            next[write++] = row;
    }
    next.resize(write);
    return true;
}

int main(int argc, char** argv) {
    if (argc != 2 || (std::string(argv[1]) != "same" && std::string(argv[1]) != "opposite")) {
        std::cerr << "Usage: enumerate same|opposite\n";
        return 2;
    }
    bool opposite = std::string(argv[1]) == "opposite";
    std::vector<Row> layer = {{encode(0, 0, 0), 1}};
    for (int depth = 0; depth <= 27; ++depth) {
        std::cout << 2 * depth << ' ' << join(layer, layer, !opposite) << '\n';
        std::vector<Row> next;
        if (depth == 27 || !advance(layer, depth % 2, opposite, next)) {
            std::cout << 2 * depth + 1 << ' ' << odd_middle(layer, depth % 2, opposite) << '\n';
            break;
        }
        std::cout << 2 * depth + 1 << ' ' << join(layer, next, opposite) << '\n';
        layer.swap(next);
    }
}
