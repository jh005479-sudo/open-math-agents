// C++17 standard library. Regenerates the forbidden factors and checks every
// weighted automaton row using integers. There is no input data file.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <queue>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
constexpr int maxLetters = 34;
constexpr int padding = 6;
constexpr int escapeRadius = 6;
constexpr int side = 2 * (maxLetters + 2 * padding + escapeRadius + 8) + 1;
constexpr int origin = (side / 2) * (side + 1);
constexpr std::array<int, 4> primalSteps = {-side - 1, -side + 1, side - 1, side + 1};
using Table = std::array<int, side * side>;

void require(bool test, const char* message) {
    if (!test) throw std::runtime_error(message);
}

bool xEven(int p) { return (p % side - side / 2) % 2 == 0; }
bool yEven(int p) { return (p / side - side / 2) % 2 == 0; }
int displacement(int p, bool vertical) {
    if (vertical) return xEven(p) ? side : -side;
    return yEven(p) ? 1 : -1;
}

// The lower-left corner indexes a face. The two opposite-parity faces
// incident to each Manhattan vertex are the endpoints of its primal bond.
std::array<int, 2> primalSites(int p) {
    if (xEven(p) == yEven(p)) return {p - 1, p - side};
    return {p, p - side - 1};
}

int exteriorPlaquette(int tail, int step, bool insideRight) {
    int left, right;
    if (step == 1) { left = tail; right = tail - side; }
    else if (step == -1) { left = tail - 1 - side; right = tail - 1; }
    else if (step == side) { left = tail - 1; right = tail; }
    else { left = tail - side; right = tail - side - 1; }
    int face = insideRight ? left : right;
    return xEven(face) == yEven(face) ? face : 0;
}

class Geometry {
    Table used{}, touched{}, exteriorEdges{}, stamp{};
    int serial = 0;
    std::vector<int> activeSites;

    bool hasUntouchedNeighbor(int a) const {
        for (int d : primalSteps) if (!touched[a + d]) return true;
        return false;
    }

    bool escapes(int start) {
        // Two-step moves group a primal path into pairs: only intermediate
        // vertices have the opposite color, hence only those are obstacles.
        for (int d : primalSteps) {
            bool straight = true;
            for (int k = 1; k < escapeRadius; k += 2)
                if (touched[start + k * d]) straight = false;
            if (straight) return true;
        }
        if (serial == 1000000000) { stamp.fill(0); serial = 0; }
        ++serial;
        std::array<int, (2 * escapeRadius + 1) * (2 * escapeRadius + 1)> todo{};
        int size = 1;
        todo[0] = start;
        stamp[start] = serial;
        for (int head = 0; head < size; ++head) {
            for (int d : primalSteps) {
                int intermediate = todo[head] + d;
                if (touched[intermediate]) continue;
                for (int e : primalSteps) {
                    int next = intermediate + e;
                    if (stamp[next] == serial) continue;
                    if (std::abs(next % side - start % side) >= escapeRadius ||
                        std::abs(next / side - start / side) >= escapeRadius)
                        return true;
                    stamp[next] = serial;
                    require(size < static_cast<int>(todo.size()), "escape queue overflow");
                    todo[size++] = next;
                }
            }
        }
        return false;
    }

    void addVertex(int p) {
        ++used[p];
        for (int a : primalSites(p)) if (++touched[a] == 1) activeSites.push_back(a);
    }

    void removeVertex(int p) {
        auto sites = primalSites(p);
        for (int i = 1; i >= 0; --i) if (--touched[sites[i]] == 0) {
            require(!activeSites.empty() && activeSites.back() == sites[i], "rollback");
            activeSites.pop_back();
        }
        --used[p];
    }

public:
    bool insideRight = false;

    void start(bool right) {
        require(activeSites.empty(), "previous run still active");
        insideRight = right;
        addVertex(origin);
        addVertex(origin + 1);
        ++exteriorEdges[exteriorPlaquette(origin, 1, right)];
    }

    void finish() {
        --exteriorEdges[exteriorPlaquette(origin, 1, insideRight)];
        removeVertex(origin + 1);
        removeVertex(origin);
    }

    // The edge is always passed in the physical, forward contour direction.
    bool add(int newVertex, int tail, int step) {
        int face = exteriorPlaquette(tail, step, insideRight);
        if (used[newVertex] || (face && exteriorEdges[face])) return false;
        addVertex(newVertex);
        // A new touch can invalidate only its endpoint or a primal neighbor.
        for (int a : primalSites(newVertex)) {
            if (!hasUntouchedNeighbor(a)) { removeVertex(newVertex); return false; }
            for (int d : primalSteps) if (touched[a+d] && !hasUntouchedNeighbor(a+d)) {
                removeVertex(newVertex);
                return false;
            }
        }
        ++exteriorEdges[face];
        return true;
    }

    void undo(int newVertex, int tail, int step) {
        --exteriorEdges[exteriorPlaquette(tail, step, insideRight)];
        removeVertex(newVertex);
    }

    bool connectedLocally() {
        for (int s : activeSites) if (!escapes(s)) return false;
        return true;
    }
};

struct Node {
    std::array<int, 4> next = {-1, -1, -1, -1};
    int suffix = 0;
    bool forbidden = false;
};

class Checker {
    std::vector<Node> nodes;
    std::vector<std::string> words = {"11", "33"}; // two consecutive turns
    Geometry board;
    std::string word;
    bool firstTurn = false;

    void buildAutomaton() {
        nodes.assign(1, Node{});
        for (const auto& w : words) {
            int state = 0;
            for (char ch : w) {
                int symbol = ch - '0';
                if (nodes[state].next[symbol] < 0) {
                    nodes[state].next[symbol] = static_cast<int>(nodes.size());
                    nodes.emplace_back();
                }
                state = nodes[state].next[symbol];
            }
            nodes[state].forbidden = true;
        }
        std::queue<int> pending;
        for (int& child : nodes[0].next) {
            if (child < 0) child = 0;
            else pending.push(child);
        }
        while (!pending.empty()) {
            int s = pending.front();
            pending.pop();
            int fallback = nodes[s].suffix;
            if (nodes[fallback].forbidden) nodes[s].forbidden = true;
            for (int j = 0; j < 4; ++j) {
                int child = nodes[s].next[j];
                if (child < 0) nodes[s].next[j] = nodes[fallback].next[j];
                else {
                    nodes[child].suffix = nodes[fallback].next[j];
                    pending.push(child);
                }
            }
        }
    }

    bool pad(int tip, bool vertical, bool turned, int remaining, bool backward) {
        if (!remaining) {
            if (backward) return board.connectedLocally();
            return pad(origin, false, firstTurn, padding, true);
        }
        for (int turn = 0; turn <= !turned; ++turn) {
            bool axis = vertical != static_cast<bool>(turn);
            int step = displacement(tip, axis);
            int next = backward ? tip - step : tip + step;
            int tail = backward ? next : tip;
            if (!board.add(next, tail, step)) continue;
            bool ok = pad(next, axis, turn, remaining - 1, backward);
            board.undo(next, tail, step);
            if (ok) return true;
        }
        return false;
    }

    void generate(int tip, bool vertical, bool turned, int state, int length, int phase) {
        for (int turn = 0; turn <= !turned; ++turn) {
            int symbol = 2 * phase + turn;
            int target = nodes[state].next[symbol];
            if (nodes[target].forbidden) continue;
            word[length] = static_cast<char>('0' + symbol);
            if (length == 0) firstTurn = turn;
            bool axis = vertical != static_cast<bool>(turn);
            int step = displacement(tip, axis);
            int next = tip + step;
            bool last = length + 1 == static_cast<int>(word.size());
            if (!board.add(next, tip, step)) {
                if (last) words.push_back(word);
                continue;
            }
            if (last) {
                if (!pad(next, axis, turn, padding, false)) words.push_back(word);
            } else generate(next, axis, turn, target, length + 1, phase ^ !turn);
            board.undo(next, tip, step);
        }
    }

    using Weight = std::uint32_t;
    using Wide = std::uint64_t;
    Wide row(const std::vector<Weight>& weights, int state, int phase) const {
        if (nodes[state].forbidden) return 0;
        Wide sum = 0;
        for (int turn = 0; turn < 2; ++turn) {
            int target = nodes[state].next[2 * phase + turn];
            if (!nodes[target].forbidden)
                sum += weights[2 * target + (phase ^ !turn)];
        }
        return sum;
    }

public:
    void run() {
        for (int length = 1; length <= maxLetters; ++length) {
            buildAutomaton();
            word.assign(length, '?');
            for (int phase : {0, 1}) {
                board.start(phase);
                generate(origin + 1, false, false, 0, 0, phase);
                board.finish();
            }
        }
        buildAutomaton();
        std::cout << "forbidden factors " << words.size() << ", trie states "
                  << nodes.size() << std::endl;
        // The normalization only finds trial weights. The proof is the final
        // set of integer inequalities, including all transient states.
        constexpr Wide scale = 100000000;
        constexpr Wide numerator = 15803, denominator = 10000;
        static_assert(numerator * numerator * numerator * numerator <
                      6237 * (denominator * denominator * denominator * denominator / 1000));
        std::vector<Weight> weights(2 * nodes.size(), 1), next(weights);
        for (int it = 0; it < 150; ++it) {
            Wide maximum = 1;
            for (int s = 0; s < static_cast<int>(nodes.size()); ++s)
                for (int p : {0, 1}) {
                    Wide value = row(weights, s, p);
                    require(value <= 2 * scale + 2, "weight out of range");
                    next[2*s+p] = static_cast<Weight>(value);
                    maximum = std::max(maximum, value);
                }
            for (std::size_t i = 0; i < weights.size(); ++i)
                weights[i] = static_cast<Weight>(1 + scale * next[i] / maximum);
        }
        for (int pass = 0; pass < 512; ++pass) {
            bool changed = false;
            for (int s = 0; s < static_cast<int>(nodes.size()); ++s)
                for (int p : {0, 1}) {
                    Wide need = (denominator * row(weights,s,p) + numerator - 1) / numerator;
                    require(need <= 2 * scale, "increase the claimed rate");
                    if (need > weights[2*s+p]) {
                        weights[2*s+p] = static_cast<Weight>(need);
                        changed = true;
                    }
                }
            if (!changed) break;
        }
        for (int s = 0; s < static_cast<int>(nodes.size()); ++s)
            for (int p : {0, 1})
                require(weights[2*s+p] >= 1 &&
                        denominator * row(weights,s,p) <= numerator * weights[2*s+p],
                        "failed transfer inequality");
        std::cout << "verified " << 2*nodes.size() << " integer transfer rows, rate "
                  << numerator << "/" << denominator << "\n";
    }
};
} // namespace

int main() {
    Checker checker;
    checker.run();
}
