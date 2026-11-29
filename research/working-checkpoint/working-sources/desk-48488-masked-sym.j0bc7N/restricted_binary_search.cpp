#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <string_view>
#include <tuple>
#include <unordered_map>
#include <vector>

namespace {
using Word = uint64_t;
using Clock = std::chrono::steady_clock;
constexpr Word full = ~Word{0};
constexpr std::array<Word, 6> inputs{
    0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0,
    0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000
};

Word canonical(Word value, Word mask = full) {
    value &= mask;
    return std::min(value, value ^ mask);
}

std::array<Word, 4> outputs(Word a, Word b, Word mask = full) {
    return {canonical(a & b, mask), canonical(a | b, mask),
            canonical(a & ~b, mask), canonical(b & ~a, mask)};
}

struct Rule { Word result, left, right; };

struct State {
    std::array<Word, 14> words{};
    unsigned count = 0;
    unsigned fuel = 0;
    bool operator==(const State &) const = default;
    bool has(Word w) const {
        return std::binary_search(words.begin(), words.begin() + count, w);
    }
    void add(Word w) { words.at(count++) = w; }
    void sort() { std::sort(words.begin(), words.begin() + count); }
};

struct StateHash {
    size_t operator()(const State &s) const {
        size_t result = s.fuel * 31 + s.count;
        for (unsigned i = 0; i < s.count; ++i) result = result * 1000003 + s.words[i];
        return result;
    }
};

bool has(const std::vector<Word> &words, Word w) {
    return w == 0 || std::find(words.begin(), words.end(), w) != words.end();
}

std::vector<Word> stock(Word mask) {
    std::vector<Word> words;
    for (Word w : inputs) {
        w = canonical(w, mask);
        if (!has(words, w)) words.push_back(w);
    }
    std::sort(words.begin(), words.end());
    return words;
}

bool separates(const State &state, unsigned next, Word yes, Word no) {
    if (!(yes && no)) return true;
    if (next == state.count) return false;
    Word word = state.words[next];
    return separates(state, next + 1, yes & word, no & word) &&
           separates(state, next + 1, yes & ~word, no & ~word);
}

struct Bound {
    Word mask;
    unsigned cost;
    std::vector<Word> stock;
    unsigned uses = 0;

    bool excludes(const State &state, const std::vector<Rule> &history) const {
        unsigned constants = 0;
        std::vector<Word> needed;
        auto require = [&](Word word) {
            word = canonical(word, mask);
            if (!has(stock, word) && !has(needed, word)) needed.push_back(word);
        };
        for (unsigned i = 0; i < state.count; ++i) {
            constants += canonical(state.words[i], mask) == 0;
            require(state.words[i]);
        }
        unsigned remaining = state.fuel > constants ? state.fuel - constants : 0;
        if (remaining + needed.size() >= cost) return false;
        for (auto rule = history.rbegin(); rule != history.rend(); ++rule) {
            const auto result = canonical(rule->result, mask);
            if (result != 0 && has(needed, result)) {
                require(rule->left);
                require(rule->right);
                if (remaining + needed.size() >= cost) return false;
            }
        }
        std::vector<Word> available = stock;
        for (const Rule &rule : history) {
            const auto result = canonical(rule.result, mask);
            if (has(available, result) || !has(needed, result)) continue;
            const auto left = canonical(rule.left, mask);
            const auto right = canonical(rule.right, mask);
            if (!has(available, left) || !has(available, right)) continue;
            const auto candidates = outputs(left, right, mask);
            if (std::find(candidates.begin(), candidates.end(), result) != candidates.end()) {
                available.push_back(result);
            }
        }
        for (unsigned i = 0; i < state.count; ++i) {
            if (!has(available, canonical(state.words[i], mask))) return false;
        }
        return remaining + available.size() - stock.size() < cost;
    }
};

struct Node {
    unsigned parent, token;
    std::vector<std::tuple<unsigned, unsigned, unsigned>> links;
    std::vector<unsigned> closingBounds;
    std::vector<std::pair<unsigned, unsigned>> closingHints;
};

using RowMap = std::array<unsigned, 64>;

Word pull(Word word, const RowMap &rows) {
    Word result = 0;
    for (unsigned i = 0; i < 64; ++i) result |= ((word >> rows[i]) & 1) << i;
    return result;
}

std::vector<RowMap> symmetries(Word goal) {
    std::vector<RowMap> result;
    std::array<unsigned, 6> axes{0, 1, 2, 3, 4, 5};
    do {
        for (unsigned flip : {0, 63}) {
            RowMap rows{};
            for (unsigned i = 0; i < 64; ++i) {
                for (unsigned j = 0; j < axes.size(); ++j) rows[i] |= ((i >> j) & 1) << axes[j];
                rows[i] ^= flip;
            }
            if (canonical(pull(goal, rows)) == goal) result.push_back(rows);
        }
    } while (std::next_permutation(axes.begin(), axes.end()));
    return result;
}

// Extend signed permutations of the independent compact input coordinates
// to permutations of the full row indices, fixing every row outside the mask.
std::vector<RowMap> maskedSymmetries(Word goal, Word mask) {
    RowMap identity;
    std::iota(identity.begin(), identity.end(), 0U);

    const auto columns = stock(mask);
    const unsigned dimensions = columns.size();
    const unsigned size = 1U << dimensions;
    std::vector<unsigned> physical(size, 64);
    unsigned rowsInMask = 0;
    for (unsigned row = 0; row < 64; ++row) {
        if ((mask >> row & 1U) == 0) continue;
        unsigned compact = 0;
        for (unsigned i = 0; i < dimensions; ++i) {
            compact |= ((columns[i] >> row) & 1U) << i;
        }
        if (physical[compact] < 64) return {identity};
        physical[compact] = row;
        ++rowsInMask;
    }
    if (rowsInMask != size) return {identity};

    std::vector<unsigned> axes(dimensions);
    std::iota(axes.begin(), axes.end(), 0U);
    std::vector<RowMap> result;
    do {
        for (unsigned flip = 0; flip < size; ++flip) {
            RowMap rows = identity;
            for (unsigned from = 0; from < size; ++from) {
                unsigned to = 0;
                for (unsigned i = 0; i < dimensions; ++i) {
                    to |= ((from >> i) & 1U) << axes[i];
                }
                rows[physical[from]] = physical[to ^ flip];
            }
            if (canonical(pull(goal, rows), mask) == goal) result.push_back(rows);
        }
    } while (std::next_permutation(axes.begin(), axes.end()));
    return result;
}

RowMap inverse(const RowMap &rows) {
    RowMap result{};
    for (unsigned i = 0; i < 64; ++i) result[rows[i]] = i;
    return result;
}

State relabel(const State &state, const RowMap &rows, Word mask) {
    State result = state;
    for (unsigned i = 0; i < state.count; ++i) {
        result.words[i] = canonical(pull(state.words[i], rows), mask);
    }
    result.sort();
    return result;
}

struct Link { unsigned dest, sym; };

struct Search {
    static constexpr int decidedLocally = -1;
    static constexpr int foundWitness = -2;
    static constexpr int stopped = -3;

    Word mask, goal;
    Clock::time_point deadline;
    std::vector<Bound> bounds;
    std::vector<Rule> history;
    std::unordered_map<State, Link, StateHash> seen;
    std::vector<Node> forest;
    std::vector<RowMap> maps, inverseMaps;
    unsigned nodes = 0;
    unsigned restricted = 0;
    bool recordBounds = false;
    bool recordHints = false;
    int usedBound = -1;
    unsigned usedSym = 0;

    int run(const State &state, unsigned parent, unsigned token) {
        usedBound = -1;
        usedSym = 0;
        if ((++nodes & 127) == 0 && (Clock::now() >= deadline || forest.size() > 500000)) {
            return stopped;
        }
        if (state.has(goal)) return foundWitness;
        if (auto known = seen.find(state); known != seen.end()) {
            usedSym = known->second.sym;
            return known->second.dest;
        }
        if (!separates(state, 0, goal, mask ^ goal)) return decidedLocally;
        for (unsigned i = 0; i < bounds.size(); ++i) {
            Bound &cut = bounds[i];
            if (cut.excludes(state, history)) {
                ++restricted;
                ++cut.uses;
                usedBound = i;
                return decidedLocally;
            }
        }
        const unsigned index = forest.size();
        forest.push_back({parent, token, {}, {}, {}});
        seen.emplace(state, Link{index, 0});
        for (unsigned i = 1; i < inverseMaps.size(); ++i) {
            seen.emplace(relabel(state, inverseMaps[i], mask), Link{index, i});
        }
        if (state.fuel == 0) return index;

        for (unsigned i = 0; i < state.count; ++i) {
            const Word a = state.words[i];
            for (unsigned j = i + 1; j < state.count; ++j) {
                const Word b = state.words[j];
                State rest;
                rest.fuel = state.fuel - 1;
                for (unsigned k = 0; k < state.count; ++k) {
                    if (k != i && k != j) rest.add(state.words[k]);
                }
                const auto possible = outputs(a, b, mask);
                for (unsigned op = 0; op < possible.size(); ++op) {
                    const Word z = possible[op];
                    if (!z || state.has(z)) continue;
                    history.push_back({z, a, b});
                    if (z == goal) return foundWitness;
                    for (unsigned keep = 0; keep < 4; ++keep) {
                        if (rest.count + 1 + (keep & 1) + (keep >> 1) > state.fuel) continue;
                        State next = rest;
                        if (keep & 1) next.add(a);
                        if (keep & 2) next.add(b);
                        next.add(z);
                        next.sort();
                        const unsigned move = (i << 8) | (j << 4) | (op << 2) | keep;
                        const int result = run(next, index + 1, move);
                        if (result == foundWitness || result == stopped) return result;
                        if (result != decidedLocally) {
                            forest[index].links.emplace_back(move, result, usedSym);
                        } else if (recordBounds && usedBound >= 0) {
                            auto &keys = forest[index].closingBounds;
                            const auto key = static_cast<unsigned>(usedBound);
                            if (std::find(keys.begin(), keys.end(), key) == keys.end()) keys.push_back(key);
                            if (recordHints) forest[index].closingHints.emplace_back(move, key);
                        }
                    }
                    history.pop_back();
                }
            }
        }
        usedSym = 0;
        return index;
    }
};
} // namespace

int main(int argc, char **argv) {
    const bool hints = argc == 2 && std::string_view(argv[1]) == "--symmetric-hints";
    const bool quotient = hints || (argc == 2 && std::string_view(argv[1]) == "--symmetric-certificate");
    const bool profiled = quotient || (argc == 2 && std::string_view(argv[1]) == "--profiled-certificate");
    const bool masked = profiled || (argc == 2 && std::string_view(argv[1]) == "--masked-certificate");
    const bool emit = masked || (argc == 2 && std::string_view(argv[1]) == "--certificate");
    if (argc != 1 && !emit) return 2;
    Word table, mask = full;
    unsigned fuel, count, milliseconds;
    while (std::cin >> table) {
        if (masked) std::cin >> mask;
        if (!(std::cin >> fuel >> count >> milliseconds)) return 2;
        Search search{};
        search.mask = mask;
        search.goal = canonical(table, mask);
        search.recordBounds = profiled;
        search.recordHints = hints;
        search.deadline = Clock::now() + std::chrono::milliseconds(milliseconds);
        if (fuel > 13 || !search.goal) return 2;
        if (quotient) {
            search.maps = mask == full ? symmetries(search.goal) : maskedSymmetries(search.goal, mask);
            for (const auto &rows : search.maps) search.inverseMaps.push_back(inverse(rows));
        }
        for (unsigned i = 0; i < count; ++i) {
            Bound cut{};
            std::cin >> cut.mask >> cut.cost;
            if (!std::cin || (mask & cut.mask) != cut.mask || !canonical(table, cut.mask)) return 2;
            cut.stock = stock(cut.mask);
            search.bounds.push_back(std::move(cut));
        }
        std::stable_sort(search.bounds.begin(), search.bounds.end(), [](const Bound &a, const Bound &b) {
            return a.cost > b.cost;
        });
        const auto initial = stock(mask);
        const unsigned exactSubset = (1U << initial.size()) - 1;
        int result = Search::decidedLocally;
        std::vector<std::tuple<unsigned, unsigned, unsigned>> rootLinks;
        for (unsigned subset = masked ? 0 : exactSubset; subset <= exactSubset; ++subset) {
            State root;
            root.fuel = fuel;
            for (unsigned j = 0; j < initial.size(); ++j) {
                if (subset & (1U << j)) root.add(initial[j]);
            }
            result = search.run(root, 0, subset);
            if (result < Search::decidedLocally) break;
            if (quotient && result >= 0) rootLinks.emplace_back(subset, result, search.usedSym);
        }
        const bool witness = result == Search::foundWitness;
        std::cout << table << ' ' << fuel << ' '
                  << (witness ? "witness" : result == Search::stopped ? "timeout" : "exhausted") << ' '
                  << search.nodes << ' ' << search.forest.size() << ' ' << search.restricted;
        if (witness) {
            for (const Rule &gate : search.history) {
                std::cout << ' ' << gate.result << ',' << gate.left << ',' << gate.right;
            }
        }
        std::cout << '\n' << std::flush;
        if (emit && result >= Search::decidedLocally) {
            if (quotient) {
                for (const auto &rows : search.maps) {
                    std::cout << "sym";
                    for (auto row : rows) std::cout << ' ' << row;
                    std::cout << '\n';
                }
                for (const auto &[token, dest, sym] : rootLinks) {
                    std::cout << "root " << token << ' ' << dest << ' ' << sym << '\n';
                }
            }
            std::vector<unsigned> indices(search.bounds.size());
            unsigned nextIndex = 0;
            for (unsigned i = 0; i < search.bounds.size(); ++i) {
                const auto &cut = search.bounds[i];
                if (cut.uses) {
                    indices[i] = nextIndex++;
                    std::cout << "bound " << cut.mask << ' ' << cut.cost << ' ' << cut.uses << '\n';
                }
            }
            for (const Node &node : search.forest) {
                std::cout << "node " << node.parent << ' ' << node.token;
                for (const auto &[move, dest, sym] : node.links) {
                    std::cout << ' ' << move << ',' << dest;
                    if (quotient) std::cout << ',' << sym;
                }
                std::cout << '\n';
                if (profiled) {
                    std::cout << "profile";
                    for (unsigned i : node.closingBounds) std::cout << ' ' << indices[i];
                    std::cout << '\n';
                }
                if (hints) {
                    std::cout << "hints";
                    for (const auto &[move, index] : node.closingHints) {
                        std::cout << ' ' << move << ',' << indices[index];
                    }
                    std::cout << '\n';
                }
            }
        }
    }
}
