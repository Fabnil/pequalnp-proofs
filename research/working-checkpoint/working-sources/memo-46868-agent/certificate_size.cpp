#include <algorithm>
#include <array>
#include <cassert>
#include <bit>
#include <chrono>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <limits>
#include <numeric>
#include <set>
#include <sstream>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

using Word = uint32_t;

Word normal(Word word) { return std::min(word, Word(~word)); }

struct State {
    std::array<Word, 8> wires{};
    unsigned width = 0;
    unsigned fuel = 0;

    auto operator==(const State &) const -> bool = default;

    void push(Word word) { wires.at(width++) = word; }

    void sort() { std::sort(wires.begin(), wires.begin() + width); }

    bool contains(Word word) const {
        return std::binary_search(wires.begin(), wires.begin() + width, word);
    }
};

struct StateHash {
    size_t operator()(const State &state) const {
        size_t hash = state.fuel * 31 + state.width;
        for (unsigned i = 0; i < state.width; ++i) hash = hash * 1000003 + state.wires[i];
        return hash;
    }
};

struct CutSet {
    std::array<uint64_t, 4> limbs{};

    auto operator==(const CutSet &) const -> bool = default;

    void set(unsigned i) { limbs.at(i / 64) |= uint64_t{1} << (i % 64); }

    CutSet operator|(CutSet rhs) const {
        for (unsigned i = 0; i < limbs.size(); ++i) rhs.limbs[i] |= limbs[i];
        return rhs;
    }

    CutSet operator^(CutSet rhs) const {
        for (unsigned i = 0; i < limbs.size(); ++i) rhs.limbs[i] ^= limbs[i];
        return rhs;
    }

    bool contains(unsigned index) const { return limbs.at(index / 64) >> (index % 64) & 1; }
};

struct CutSetHash {
    size_t operator()(const CutSet &cutSet) const {
        size_t hash = 0;
        for (uint64_t limb : cutSet.limbs) hash = hash * 1000003 + limb;
        return hash;
    }
};

using Witnesses = std::unordered_set<CutSet, CutSetHash>;

using AssignmentMap = std::array<unsigned, 32>;

Word permute(Word word, const AssignmentMap &assignments) {
    Word result = 0;
    for (unsigned assignment = 0; assignment < 32; ++assignment)
        result |= ((word >> assignment) & 1U) << assignments[assignment];
    return result;
}

struct BytePermutation {
    std::array<std::array<Word, 256>, 4> bytes{};

    explicit BytePermutation(const AssignmentMap &assignments) {
        for (unsigned position = 0; position < 4; ++position)
            for (Word byte = 0; byte < 256; ++byte)
                bytes[position][byte] = permute(byte << (position * 8), assignments);
    }

    Word operator()(Word word) const {
        return bytes[0][word & 255] | bytes[1][word >> 8 & 255] |
               bytes[2][word >> 16 & 255] | bytes[3][word >> 24];
    }
};

std::vector<BytePermutation> automorphisms(Word goal) {
    std::vector<BytePermutation> result;
    std::array<unsigned, 5> coordinates{0, 1, 2, 3, 4};
    do {
        AssignmentMap assignments{};
        for (unsigned a = 0; a < assignments.size(); ++a)
            for (unsigned i = 0; i < coordinates.size(); ++i)
                assignments[a] |= ((a >> i) & 1U) << coordinates[i];
        if (permute(goal, assignments) == goal) result.emplace_back(assignments);
    } while (std::next_permutation(coordinates.begin(), coordinates.end()));
    return result;
}

struct LayerStats {
    size_t states = 0;
    size_t branches = 0;
    size_t deadEnds = 0;
    size_t retainedWords = 0;
    std::set<Word> dictionary;
    std::array<size_t, 9> widths{};
};

struct Search {
    Word goal;
    std::vector<std::pair<unsigned, unsigned>> comparisons;
    CutSet targetCuts;
    std::unordered_map<Word, CutSet> wireCuts;
    std::vector<BytePermutation> permutations;
    std::unordered_set<State, StateHash> failed;
    std::array<LayerStats, 9> layers;
    Witnesses rejectionWitnesses;
    std::array<Witnesses, 9> layerWitnesses;
    unsigned calls = 0;
    bool stopped = false;
    std::chrono::steady_clock::time_point deadline;

    explicit Search(Word target, bool symmetry)
        : goal(normal(target)), deadline(std::chrono::steady_clock::now() + std::chrono::seconds(4)) {
        for (unsigned a = 0; a < 32; ++a)
            for (unsigned b = a + 1; b < 32; ++b)
                if (((goal >> a) ^ (goal >> b)) & 1U) {
                    targetCuts.set(comparisons.size());
                    comparisons.emplace_back(a, b);
                }
        if (symmetry) permutations = automorphisms(goal);
    }

    CutSet cuts(Word word) {
        auto previous = wireCuts.find(word);
        if (previous != wireCuts.end()) return previous->second;
        CutSet result;
        for (unsigned i = 0; i < comparisons.size(); ++i) {
            const auto [a, b] = comparisons[i];
            if (((word >> a) ^ (word >> b)) & 1U) result.set(i);
        }
        wireCuts.emplace(word, result);
        return result;
    }

    State canonical(State state) const {
        state.sort();
        State least = state;
        for (unsigned i = 1; i < permutations.size(); ++i) {
            State transformed = state;
            for (unsigned j = 0; j < state.width; ++j)
                transformed.wires[j] = permutations[i](state.wires[j]);
            transformed.sort();
            if (transformed.wires < least.wires) least = transformed;
        }
        return least;
    }

    bool solve(const State &state) {
        if ((++calls & 4095) == 0 && std::chrono::steady_clock::now() >= deadline) stopped = true;
        if (stopped) return false;
        if (state.contains(goal)) return true;
        if (failed.contains(state)) return false;
        auto &layer = layers.at(state.fuel);
        bool branch = false;

        if (state.fuel != 0) {
            for (unsigned i = 0; i < state.width; ++i) {
                Word a = state.wires[i];
                for (unsigned j = i + 1; j < state.width; ++j) {
                    Word b = state.wires[j];
                    std::array<Word, 4> values{normal(a & b), normal(a | b), normal(a & ~b), normal(b & ~a)};
                    State rest;
                    rest.fuel = state.fuel - 1;
                    CutSet restCuts;
                    for (unsigned w = 0; w < state.width; ++w) {
                        if (w == i || w == j) continue;
                        Word wire = state.wires[w];
                        rest.push(wire);
                        restCuts = restCuts | cuts(wire);
                    }
                    CutSet aCuts = cuts(a);
                    CutSet bCuts = cuts(b);
                    for (Word value : values) {
                        if (value == 0 || state.contains(value)) continue;
                        if (value == goal) return true;
                        CutSet base = restCuts | cuts(value);
                        for (unsigned keep = 0; keep < 4; ++keep) {
                            if (rest.width + 1 + (keep & 1) + (keep >> 1) > state.fuel) continue;
                            CutSet nextCuts = base;
                            if (keep & 1) nextCuts = nextCuts | aCuts;
                            if (keep & 2) nextCuts = nextCuts | bCuts;
                            if (nextCuts != targetCuts) {
                                if (!permutations.empty()) {
                                    CutSet missed = targetCuts ^ nextCuts;
                                    rejectionWitnesses.insert(missed);
                                    layerWitnesses[state.fuel].insert(missed);
                                }
                                continue;
                            }
                            State next = rest;
                            next.push(value);
                            if (keep & 1) next.push(a);
                            if (keep & 2) next.push(b);
                            ++layer.branches;
                            branch = true;
                            if (solve(canonical(next))) return true;
                            if (stopped) return false;
                        }
                    }
                }
            }
        }

        failed.insert(state);
        ++layer.states;
        layer.deadEnds += !branch;
        layer.retainedWords += state.width;
        ++layer.widths.at(state.width);
        layer.dictionary.insert(state.wires.begin(), state.wires.begin() + state.width);
        return false;
    }

    void report(bool success) const {
        std::cout << "target(norm)=" << goal << "  valid=" << success << "  stopped=" << stopped
                  << "  automorphisms=" << permutations.size() << "  calls=" << calls
                  << "  memo=" << failed.size() << "  word-cuts=" << wireCuts.size() << '\n';
        std::cout << "fuel  states  branches  deadEnds  words  distinct  widths\n";
        for (unsigned fuel = 0; fuel < layers.size(); ++fuel) {
            const auto &layer = layers[fuel];
            std::cout << fuel << '\t' << layer.states << '\t' << layer.branches << '\t' << layer.deadEnds
                      << '\t' << layer.retainedWords << '\t' << layer.dictionary.size() << '\t';
            for (auto width : layer.widths) std::cout << width << ' ';
            std::cout << '\n';
        }
    }

    static std::vector<unsigned> witnessCover(const Witnesses &witnesses) {
        std::vector<CutSet> uncovered(witnesses.begin(), witnesses.end());
        std::vector<unsigned> chosen;
        while (!uncovered.empty()) {
            std::array<unsigned, 256> counts{};
            for (auto &cutSet : uncovered) {
                for (unsigned i = 0; i < cutSet.limbs.size(); ++i) {
                    uint64_t limb = cutSet.limbs[i];
                    while (limb) {
                        ++counts[i*64 + std::countr_zero(limb)];
                        limb &= limb - 1;
                    }
                }
            }
            unsigned cut = std::max_element(counts.begin(), counts.end()) - counts.begin();
            assert(counts[cut] > 0);
            chosen.push_back(cut);
            std::erase_if(uncovered, [cut](const CutSet &witnesses) { return witnesses.contains(cut); });
        }

        return chosen;
    }

    void reportWitnesses() const {
        if (rejectionWitnesses.empty()) return;
        auto chosen = witnessCover(rejectionWitnesses);
        std::cout << "Distinct rejection witnesses=" << rejectionWitnesses.size()
                  << "  chosen cuts=" << chosen.size() << "/" << comparisons.size() << '\n';
        for (unsigned cut : chosen) {
            auto [a,b] = comparisons[cut];
            std::cout << '(' << a << ',' << b << ") ";
        }
        std::cout << '\n';
        std::cout << "Chosen cuts by fuel:";
        for (const auto &witnesses : layerWitnesses) std::cout << ' ' << witnessCover(witnesses).size();
        std::cout << '\n';
    }

    static std::string encode(const State &state) {
        std::ostringstream hex;
        hex << '1' << std::hex << std::setfill('0');
        for (unsigned i = state.width; i > 0; --i) hex << std::setw(8) << state.wires[i - 1];
        return hex.str();
    }

    static void printTree(const std::vector<std::string> &keys, size_t lo, size_t hi) {
        if (lo == hi) {
            std::cout << ".empty";
            return;
        }
        size_t mid = lo + (hi - lo) / 2;
        std::cout << "(.branch 0x" << keys[mid] << ' ';
        printTree(keys, lo, mid);
        std::cout << ' ';
        printTree(keys, mid + 1, hi);
        std::cout << ')';
    }

    void emitLean(std::string_view tag) const {
        std::array<std::vector<std::string>, 9> byFuel;
        for (const auto &state : failed) byFuel[state.fuel].push_back(encode(state));
        for (auto &keys : byFuel) {
            std::sort(keys.begin(), keys.end(), [](const auto &lhs, const auto &rhs) {
                return lhs.size() != rhs.size() ? lhs.size() < rhs.size() : lhs < rhs;
            });
        }

        std::cout << "\nnamespace Certificate46868." << tag << "\n\ndef goal : W := " << goal << "\n";
        auto printCuts = [this](std::string_view name, const Witnesses &witnesses) {
            std::cout << "def " << name << " : List Cut := [";
            auto chosen = witnessCover(witnesses);
            for (unsigned i = 0; i < chosen.size(); ++i) {
                if (i) std::cout << ", ";
                auto [a, b] = comparisons[chosen[i]];
                std::cout << "⟨" << a << ", " << b << "⟩";
            }
            std::cout << "]\n";
        };
        printCuts("cuts", rejectionWitnesses);
        printCuts("terminalCuts", layerWitnesses[3]);
        for (unsigned fuel = 4; fuel < byFuel.size(); ++fuel) {
            if (!byFuel[fuel].empty()) {
                printCuts("cuts" + std::to_string(fuel), layerWitnesses[fuel]);
            }
        }
        std::cout << '\n';

        for (unsigned fuel = 0; fuel < byFuel.size(); ++fuel) {
            if (byFuel[fuel].empty()) continue;
            std::cout << "def layer" << fuel << " : StateTree :=\n  ";
            printTree(byFuel[fuel], 0, byFuel[fuel].size());
            std::cout << '\n';
        }
        std::cout << "\ndef table : Nat → StateTree\n";
        for (unsigned fuel = 0; fuel < byFuel.size(); ++fuel)
            if (!byFuel[fuel].empty()) std::cout << "  | " << fuel << " => layer" << fuel << '\n';
        std::cout << "  | _ => .empty\n\n";

        std::cout << "def firstTerminal : Nat → StateTree\n  | 3 => ";
        printTree(byFuel[3], 0, 1);
        std::cout << "\n  | _ => .empty\n\nend Certificate46868." << tag << '\n';
    }
};

int main(int argc, char **argv) {
    constexpr std::array<Word, 5> inputs{0xaaaaaaaa, 0xcccccccc, 0xf0f0f0f0, 0xff00ff00, 0xffff0000};
    std::string_view mode = argc > 1 ? argv[1] : "";
    if (!mode.empty() && mode != "--emit-pin0" && mode != "--emit-pin2") return 2;
    for (Word target : {0xeaa8a880U, 0xeeeaeaa8U}) {
        if (mode == "--emit-pin0" && target != 0xeaa8a880U) continue;
        if (mode == "--emit-pin2" && target != 0xeeeaeaa8U) continue;
        for (bool symmetry : {false, true}) {
            if (!mode.empty() && !symmetry) continue;
            State root;
            root.fuel = 8;
            for (Word word : inputs) root.push(normal(word));
            root.sort();
            Search search(target, symmetry);
            CutSet rootCuts;
            for (unsigned i = 0; i < root.width; ++i) rootCuts = rootCuts | search.cuts(root.wires[i]);
            assert(rootCuts == search.targetCuts);
            bool success = search.solve(root);
            if (search.stopped || success) return 1;
            if (mode.empty()) {
                search.report(success);
                search.reportWitnesses();
            } else {
                search.emitLean(target == 0xeaa8a880U ? "Pin0" : "Pin2");
            }
        }
    }
}
