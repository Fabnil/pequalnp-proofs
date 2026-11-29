#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <limits>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace {
using Word = uint64_t;
using Clock = std::chrono::steady_clock;
using Signature = std::array<Word, 7>;
using AssignmentMap = std::array<unsigned, 64>;
constexpr std::array<Word, 6> inputs{
    0xaaaaaaaaaaaaaaaaULL, 0xccccccccccccccccULL, 0xf0f0f0f0f0f0f0f0ULL,
    0xff00ff00ff00ff00ULL, 0xffff0000ffff0000ULL, 0xffffffff00000000ULL
};

struct State {
    Word wires[13]{};
    unsigned size = 0;
    unsigned remaining = 0;

    bool operator==(const State& other) const {
        return remaining == other.remaining && size == other.size &&
               std::equal(wires, wires + size, other.wires);
    }
};

struct StateHash {
    size_t operator()(const State& s) const {
        Word h = s.remaining * 0x9e3779b97f4a7c15ULL + s.size;
        for (unsigned i = 0; i < s.size; ++i) {
            Word x = s.wires[i];
            x ^= x >> 33;
            x *= 0xff51afd7ed558ccdULL;
            h = (h ^ x) * 0x517cc1b727220a95ULL;
        }
        return h ^ (h >> 29);
    }
};

struct Gate {
    bool use_or;
    Word left, right, output;
};

struct Move {
    State next;
    Gate gate;
    unsigned priority;
};

class Search {
    const Word target;
    const Clock::time_point deadline;
    Word minimal_positive = 0;
    Word maximal_negative = 0;
    std::vector<std::pair<unsigned, unsigned>> comparisons;
    Signature all{};
    unsigned chunks = 0;
    bool order_moves;
    bool spread_prefixes;
    bool truncated = false;
    unsigned branch_limit = std::numeric_limits<unsigned>::max();
    unsigned initial_budget = 0;
    std::unordered_map<Word, Signature> signatures;
    std::unordered_set<State, StateHash> rejected;
    std::vector<AssignmentMap> symmetries;

    static Word permute(Word word, const AssignmentMap& mapping) {
        Word result = 0;
        for (; word; word &= word - 1)
            result |= Word{1} << mapping[__builtin_ctzll(word)];
        return result;
    }

    void find_symmetries() {
        std::array<unsigned, 6> order{0, 1, 2, 3, 4, 5};
        while (std::next_permutation(order.begin(), order.end())) {
            AssignmentMap mapping{};
            for (unsigned a = 0; a < mapping.size(); ++a)
                for (unsigned i = 0; i < order.size(); ++i)
                    mapping[a] |= ((a >> i) & 1) << order[i];
            if (permute(target, mapping) == target) symmetries.push_back(mapping);
        }
    }

    State canonical_root_successor(const State& state) const {
        State best = state;
        for (const auto& mapping : symmetries) {
            State candidate;
            candidate.size = state.size;
            candidate.remaining = state.remaining;
            for (unsigned i = 0; i < state.size; ++i)
                candidate.wires[i] = permute(state.wires[i], mapping);
            std::sort(candidate.wires, candidate.wires + candidate.size);
            if (std::lexicographical_compare(candidate.wires, candidate.wires + candidate.size,
                                             best.wires, best.wires + best.size))
                best = candidate;
        }
        return best;
    }

    Signature signature(Word wire) {
        if (auto it = signatures.find(wire); it != signatures.end()) return it->second;
        Signature s{};
        for (unsigned i = 0; i < comparisons.size(); ++i) {
            auto [p, q] = comparisons[i];
            if ((wire >> p & 1) && !(wire >> q & 1)) s[i / 64] |= Word{1} << (i % 64);
        }
        if (signatures.size() < 40000) signatures.emplace(wire, s);
        return s;
    }

    bool covers(const Signature& actual, const Signature& needed) const {
        for (unsigned c = 0; c < chunks; ++c) {
            if ((actual[c] & needed[c]) != needed[c]) return false;
        }
        return true;
    }

    bool try_prefixes(std::vector<Move> moves) {
        for (unsigned allotment = 320; !moves.empty(); allotment *= 2) {
            std::vector<Move> pending;
            for (const auto& move : moves) {
                branch_limit = nodes + allotment;
                truncated = false;
                if (solve(move.next)) {
                    proof.push_back(move.gate);
                    return true;
                }
                if (timed_out) return false;
                if (truncated) pending.push_back(move);
            }
            moves.swap(pending);
        }
        truncated = false;
        return false;
    }

public:
    bool timed_out = false;
    unsigned nodes = 0;
    std::vector<Gate> proof;

    Search(Word target, unsigned milliseconds, bool order, bool spread, bool symmetric)
        : target(target), deadline(Clock::now() + std::chrono::milliseconds(milliseconds)),
          order_moves(order), spread_prefixes(spread) {
        if (symmetric) find_symmetries();
        for (unsigned a = 0; a < 64; ++a) {
            const bool positive = target >> a & 1;
            bool extreme = true;
            for (unsigned j = 0; j < inputs.size(); ++j) {
                const auto b = a ^ (1 << j);
                if (positive == static_cast<bool>(a >> j & 1) &&
                    positive == static_cast<bool>(target >> b & 1)) extreme = false;
            }
            if (extreme && positive) minimal_positive |= Word{1} << a;
            if (extreme && !positive) maximal_negative |= Word{1} << a;
        }
        for (Word p = minimal_positive; p; p &= p - 1) {
            for (Word q = maximal_negative; q; q &= q - 1)
                comparisons.emplace_back(__builtin_ctzll(p), __builtin_ctzll(q));
        }
        if (comparisons.size() > all.size() * 64) comparisons.resize(all.size() * 64);
        for (unsigned i = 0; i < comparisons.size(); ++i) all[i / 64] |= Word{1} << (i % 64);
        chunks = (comparisons.size() + 63) / 64;
    }

    bool solve(const State& state) {
        if ((++nodes & 1023) == 0 && Clock::now() >= deadline) timed_out = true;
        if (nodes >= branch_limit) truncated = true;
        if (timed_out || state.size == 0 || state.size > state.remaining + 1) return false;
        if (truncated) return false;
        if (state.size == 1) return state.wires[0] == target;
        if (state.remaining == 0 || rejected.count(state)) return false;
        const bool schedule_prefixes = spread_prefixes && state.remaining == initial_budget;
        const bool sort_moves = schedule_prefixes || (order_moves);
        std::vector<Move> moves;

        std::array<Signature, 13> coverage{};
        for (unsigned i = 0; i < state.size; ++i) coverage[i] = signature(state.wires[i]);
        std::array<Signature, 14> suffix{};
        for (unsigned i = state.size; i > 0; --i) {
            for (unsigned c = 0; c < chunks; ++c) suffix[i - 1][c] = suffix[i][c] | coverage[i - 1][c];
        }
        Signature before_left{};
        for (unsigned i = 0; i < state.size; ++i) {
            Signature between = before_left;
            for (unsigned j = i + 1; j < state.size; ++j) {
                const Word left = state.wires[i], right = state.wires[j];
                Signature needed{};
                for (unsigned c = 0; c < chunks; ++c) needed[c] = all[c] & ~(between[c] | suffix[j + 1][c]);
                for (bool use_or : {true, false}) {
                    const Word result = use_or ? (left | right) : (left & right);
                    if (((result ^ target) & (minimal_positive | maximal_negative)) == 0) {
                        proof.push_back({use_or, left, right, result});
                        return true;
                    }
                    if (result == 0 || result == ~Word{0} ||
                        std::binary_search(state.wires, state.wires + state.size, result) ||
                        state.remaining <= 1) continue;
                    const auto extent = signature(result);
                    const unsigned keep_max = state.remaining - (state.size - 1);
                    for (unsigned keep = 0; keep < 4; ++keep) {
                        if (static_cast<unsigned>(__builtin_popcount(keep)) > keep_max) continue;
                        Signature still_needed = needed;
                        for (unsigned c = 0; c < chunks; ++c) {
                            if (keep & 1) still_needed[c] &= ~coverage[i][c];
                            if (keep & 2) still_needed[c] &= ~coverage[j][c];
                        }
                        if (!covers(extent, still_needed)) continue;
                        State next;
                        next.remaining = state.remaining - 1;
                        for (unsigned k = 0; k < state.size; ++k) {
                            if ((k != i || (keep & 1)) && (k != j || (keep & 2)))
                                next.wires[next.size++] = state.wires[k];
                        }
                        next.wires[next.size++] = result;
                        std::sort(next.wires, next.wires + next.size);
                        if (sort_moves) {
                            const unsigned missed = __builtin_popcountll(~result & minimal_positive);
                            const unsigned false_yes = __builtin_popcountll(result & maximal_negative);
                            unsigned fragile = 0;
                            for (unsigned c = 0; c < chunks; ++c) {
                                Word seen = extent[c];
                                Word covered_twice = 0;
                                for (unsigned k = 0; k < state.size; ++k) {
                                    if ((k == i && !(keep & 1)) || (k == j && !(keep & 2))) continue;
                                    covered_twice |= seen & coverage[k][c];
                                    seen |= coverage[k][c];
                                }
                                fragile += __builtin_popcountll(all[c] & ~covered_twice);
                            }
                            const unsigned priority = (missed + false_yes) * 7
                                + std::min(missed, false_yes) * 3 + fragile / 3;
                            moves.push_back({next, {use_or, left, right, result}, priority});
                            continue;
                        }
                        if (solve(next)) {
                            proof.push_back({use_or, left, right, result});
                            return true;
                        }
                        if (timed_out || truncated) return false;
                    }
                }
                for (unsigned c = 0; c < chunks; ++c) between[c] |= coverage[j][c];
            }
            for (unsigned c = 0; c < chunks; ++c) before_left[c] |= coverage[i][c];
        }
        if (sort_moves) {
            std::stable_sort(moves.begin(), moves.end(), [](const Move& a, const Move& b) {
                return a.priority < b.priority;
            });
            if (schedule_prefixes && !symmetries.empty()) {
                std::unordered_set<State, StateHash> representatives;
                auto duplicates = std::remove_if(moves.begin(), moves.end(), [&](const Move& move) {
                    return !representatives.insert(canonical_root_successor(move.next)).second;
                });
                moves.erase(duplicates, moves.end());
            }
            if (schedule_prefixes) return try_prefixes(std::move(moves));
            unsigned tried = 0;
            for (const auto& move : moves) {
                if (order_moves && ++tried > 12) break;
                if (solve(move.next)) {
                    proof.push_back(move.gate);
                    return true;
                }
                if (timed_out || truncated) return false;
            }
        }
        if (rejected.size() < 200000) rejected.insert(state);
        return false;
    }

    bool run(unsigned budget) {
        State state;
        initial_budget = budget;
        state.remaining = budget;
        for (unsigned i = 0; i < inputs.size(); ++i) {
            bool essential = false;
            for (unsigned a = 0; a < 64; ++a)
                essential |= ((target >> a) ^ (target >> (a ^ (1 << i)))) & 1;
            if (essential) state.wires[state.size++] = inputs[i];
        }
        std::sort(state.wires, state.wires + state.size);
        return solve(state);
    }
};
}

int main(int argc, char** argv) {
    Word target;
    unsigned budget, milliseconds;
    std::string_view mode = argc > 1 ? argv[1] : "";
    while (std::cin >> target >> budget >> milliseconds) {
        if (target == 0 || target == ~Word{0} || budget > 15) return 2;
        const bool symmetric = mode == "symmetric";
        Search search(target, milliseconds, mode == "ranked", mode == "prefixes" || symmetric, symmetric);
        if (!search.run(budget)) {
            std::cout << target << ' ' << (search.timed_out ? "timeout" : "excluded") << ' '
                      << search.nodes << '\n' << std::flush;
            continue;
        }
        std::unordered_map<Word, unsigned> index;
        for (unsigned i = 0; i < inputs.size(); ++i) index[inputs[i]] = i;
        std::cout << target << " witness " << search.proof.size() << ' ' << search.nodes;
        for (auto it = search.proof.rbegin(); it != search.proof.rend(); ++it) {
            std::cout << ' ' << (it->use_or ? "or" : "and") << ' ' << index.at(it->left) << ' ' << index.at(it->right);
            index[it->output] = static_cast<unsigned>(6 + (it - search.proof.rbegin()));
        }
        std::cout << '\n' << std::flush;
    }
}
