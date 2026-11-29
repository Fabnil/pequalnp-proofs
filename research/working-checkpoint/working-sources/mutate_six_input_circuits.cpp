#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <vector>

namespace {
using Word = uint64_t;
using AxisMap = std::array<unsigned, 64>;
constexpr std::array<Word, 6> inputs{
    0xaaaaaaaaaaaaaaaaULL, 0xccccccccccccccccULL, 0xf0f0f0f0f0f0f0f0ULL,
    0xff00ff00ff00ff00ULL, 0xffff0000ffff0000ULL, 0xffffffff00000000ULL
};
constexpr unsigned max_gates = 16;

struct Gate {
    bool disjunction;
    unsigned left, right;
};

struct Match {
    unsigned target, permutation;
    bool dual;
};

struct Witness {
    unsigned donor, changed_gate, permutation;
    Gate replacement;
    bool dual;
};

std::vector<AxisMap> permutations() {
    std::vector<AxisMap> maps;
    std::array<unsigned, 6> order{0, 1, 2, 3, 4, 5};
    do {
        AxisMap mapping{};
        for (unsigned a = 0; a < mapping.size(); ++a)
            for (unsigned i = 0; i < order.size(); ++i)
                mapping[a] |= ((a >> i) & 1) << order[i];
        maps.push_back(mapping);
    } while (std::next_permutation(order.begin(), order.end()));
    return maps;
}

Word permute(Word table, const AxisMap& map) {
    Word result = 0;
    for (Word set = table; set; set &= set - 1)
        result |= Word{1} << map[std::countr_zero(set)];
    return result;
}

Word dual(Word table) {
    Word result = 0;
    for (Word unset = ~table; unset; unset &= unset - 1)
        result |= Word{1} << (63 - std::countr_zero(unset));
    return result;
}

uint32_t live_wires(const std::vector<Gate>& gates, unsigned output) {
    uint32_t live = uint32_t{1} << output;
    for (unsigned i = gates.size(); i > 0; --i) {
        if (live >> (i + 5) & 1) {
            const auto& gate = gates[i - 1];
            live |= uint32_t{1} << gate.left;
            live |= uint32_t{1} << gate.right;
        }
    }
    return live;
}

Word evaluate(const Gate& g, const std::array<Word, max_gates + 6>& w) {
    return g.disjunction ? w[g.left] | w[g.right] : w[g.left] & w[g.right];
}
}

int main() {
    unsigned target_count, donor_count;
    if (!(std::cin >> target_count >> donor_count)) return 2;
    const auto maps = permutations();
    std::unordered_multimap<Word, Match> index;
    index.reserve(2 * target_count * maps.size());
    std::vector<unsigned> best_sizes(target_count);
    std::vector<Witness> best(target_count);
    std::vector<bool> found(target_count, false);
    for (unsigned id = 0; id < target_count; ++id) {
        Word table;
        unsigned limit;
        if (!(std::cin >> table >> limit)) return 2;
        best_sizes[id] = limit + 1;
        const Word flipped = dual(table);
        for (unsigned p = 0; p < maps.size(); ++p) {
            index.emplace(permute(table, maps[p]), Match{id, p, false});
            index.emplace(permute(flipped, maps[p]), Match{id, p, true});
        }
    }
    for (unsigned donor = 0; donor < donor_count; ++donor) {
        unsigned count, output;
        if (!(std::cin >> count >> output) || count > max_gates || output >= count + 6) return 2;
        std::vector<Gate> gates(count);
        std::array<Word, max_gates + 6> original{};
        std::copy(inputs.begin(), inputs.end(), original.begin());
        for (unsigned i = 0; i < count; ++i) {
            auto& g = gates[i];
            if (!(std::cin >> g.disjunction >> g.left >> g.right) ||
                    g.left >= i + 6 || g.right >= i + 6) return 2;
            original[i + 6] = evaluate(g, original);
        }
        const auto live = live_wires(gates, output);
        for (unsigned i = 0; i < count && i + 6 <= output; ++i) {
            if (!(live >> (i + 6) & 1)) continue;
            const Gate old = gates[i];
            for (unsigned left = 0; left < i + 6; ++left) {
                for (unsigned right = left + 1; right < i + 6; ++right) {
                    for (bool is_or : {false, true}) {
                        const Gate change{is_or, left, right};
                        gates[i] = change;
                        auto values = original;
                        for (unsigned j = i; j + 6 <= output; ++j)
                            values[j + 6] = evaluate(gates[j], values);
                        const auto [start, end] = index.equal_range(values[output]);
                        if (start == end) continue;
                        const unsigned size = std::popcount(live_wires(gates, output) & ~uint32_t{63});
                        for (auto it = start; it != end; ++it) {
                            const Match& hit = it->second;
                            if (size >= best_sizes[hit.target]) continue;
                            best_sizes[hit.target] = size;
                            best[hit.target] = {donor, i, hit.permutation, change, hit.dual};
                            found[hit.target] = true;
                        }
                    }
                }
            }
            gates[i] = old;
        }
    }
    for (unsigned id = 0; id < target_count; ++id) {
        if (!found[id]) continue;
        const auto& hit = best[id];
        const auto& g = hit.replacement;
        std::cout << id << ' ' << hit.donor << ' ' << hit.changed_gate << ' '
                  << g.disjunction << ' ' << g.left << ' ' << g.right << ' '
                  << hit.permutation << ' ' << hit.dual << ' ' << best_sizes[id] << '\n';
    }
}
