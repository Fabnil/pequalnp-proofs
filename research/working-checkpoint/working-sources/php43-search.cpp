#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <random>
#include <set>
#include <vector>

namespace {
constexpr unsigned variables = 12;
constexpr unsigned all_variables = (1U << variables) - 1;
using Ancestors = std::bitset<256>;

struct Line {
    unsigned clause;
    int positive_parent;
    int negative_parent;
    unsigned pivot;
    Ancestors ancestors;
};

struct Search {
    std::mt19937 random{7317};
    std::vector<Line> proof;
    unsigned mode = 0;
    unsigned activity[variables]{};

    void restart() {
        proof.clear();
        for (unsigned pigeon = 0; pigeon < 4; ++pigeon) {
            line(7U << (3 * pigeon), -1, -1, 0);
        }
        for (unsigned hole = 0; hole < 3; ++hole) {
            for (unsigned first = 0; first < 4; ++first) {
                for (unsigned second = first + 1; second < 4; ++second) {
                    const unsigned clause = (1U << (variables + 3 * first + hole)) |
                                            (1U << (variables + 3 * second + hole));
                    line(clause, -1, -1, 0);
                }
            }
        }
        for (auto &weight : activity) weight = random() % 9;
        mode = random() % 16;
    }

    int line(unsigned clause, int positive, int negative, unsigned pivot) {
        for (unsigned index = 0; index < proof.size(); ++index) {
            if (proof[index].clause == clause) return index;
        }
        if (proof.size() == Ancestors{}.size()) std::abort();
        Ancestors ancestors;
        if (positive >= 0) {
            ancestors = proof[positive].ancestors | proof[negative].ancestors;
        }
        const int index = proof.size();
        ancestors.set(index);
        proof.push_back({clause, positive, negative, pivot, ancestors});
        return index;
    }

    int refute(unsigned yes, unsigned no) {
        const unsigned unassigned = all_variables ^ (yes | no);
        const unsigned satisfied = yes | (no << variables);
        int conflict = -1;
        unsigned conflict_score = 0;
        unsigned counts[2][variables]{};
        unsigned units[2][variables]{};
        for (unsigned index = 0; index < proof.size(); ++index) {
            auto const &entry = proof[index];
            if (entry.clause & satisfied) continue;
            unsigned positives = entry.clause & unassigned;
            unsigned negatives = (entry.clause >> variables) & unassigned;
            const unsigned width = std::popcount(positives) + std::popcount(negatives);
            if (width == 0) {
                const unsigned score = (mode & 1 ? 12 * entry.ancestors.count() : 0) +
                                       (mode & 2 ? 17 * std::popcount(entry.clause) : 0) +
                                       random() % 13;
                if (conflict < 0 || score < conflict_score) {
                    conflict = index;
                    conflict_score = score;
                }
            } else if (conflict < 0) {
                const unsigned weight = 64 >> std::min(width, 5U);
                for (unsigned value = 0; value < 2; ++value) {
                    unsigned rest = value ? positives : negatives;
                    while (rest) {
                        const unsigned var = std::countr_zero(rest);
                        rest &= rest - 1;
                        counts[value][var] += weight;
                        units[value][var] += width == 1;
                    }
                }
            }
        }
        if (conflict >= 0) return conflict;
        unsigned selected = variables;
        unsigned best = 0;
        for (unsigned rest = unassigned; rest; rest &= rest - 1) {
            const unsigned var = std::countr_zero(rest);
            const unsigned balance = std::min(counts[0][var], counts[1][var]);
            const unsigned count = counts[0][var] + counts[1][var];
            const unsigned unit_count = units[0][var] + units[1][var];
            const unsigned score = (unit_count > 0 ? 2048 : 0) +
                                   (mode & 4 ? 2 * balance : count) + activity[var] +
                                   random() % (mode & 8 ? 120 : 20);
            if (selected == variables || score > best) {
                selected = var;
                best = score;
            }
        }
        if (selected == variables) std::abort();
        const unsigned positive = 1U << selected;
        const unsigned negative = positive << variables;
        const bool first_value = (random() % 4 == 0) ? (random() % 2) :
            (16 * units[1][selected] + counts[1][selected] >
             16 * units[0][selected] + counts[0][selected]);
        int low;
        int high;
        if (first_value) {
            high = refute(yes | positive, no);
            if (!(proof[high].clause & negative)) return high;
            low = refute(yes, no | positive);
            if (!(proof[low].clause & positive)) return low;
        } else {
            low = refute(yes, no | positive);
            if (!(proof[low].clause & positive)) return low;
            high = refute(yes | positive, no);
            if (!(proof[high].clause & negative)) return high;
        }
        activity[selected] += 3;
        return line((proof[low].clause & ~positive) | (proof[high].clause & ~negative),
                    low, high, selected);
    }

    void print(int root) const {
        auto const &used = proof[root].ancestors;
        int rank[256];
        int count = 0;
        for (unsigned index = 0; index < proof.size(); ++index) {
            if (!used.test(index)) continue;
            rank[index] = count++;
            auto const &entry = proof[index];
            std::cout << entry.clause << ' ';
            if (entry.positive_parent < 0) std::cout << "-1 -1 0\n";
            else std::cout << rank[entry.positive_parent] << ' ' << rank[entry.negative_parent]
                           << ' ' << entry.pivot << '\n';
        }
        std::cout << std::flush;
    }
};
}

int main(int argc, char **argv) {
    Search search;
    const unsigned attempts = argc > 1 ? std::stoul(argv[1]) : 50000;
    const bool collect = argc > 2 && std::string_view(argv[2]) == "pool";
    std::set<std::array<unsigned, 4>> options;
    unsigned best = 256;
    for (unsigned index = 0; index < attempts; ++index) {
        search.restart();
        const int root = search.refute(0, 0);
        const unsigned used = search.proof[root].ancestors.count();
        if (collect) {
            for (auto const &line : search.proof) {
                if (line.positive_parent < 0) continue;
                options.insert({line.clause, search.proof[line.positive_parent].clause,
                                search.proof[line.negative_parent].clause, line.pivot});
            }
        }
        if (used < best) {
            best = used;
            std::cerr << index << ' ' << best << '\n';
            if (best <= 55 && !collect) {
                search.print(root);
                return 0;
            }
        }
    }
    for (auto const &[clause, positive, negative, pivot] : options) {
        std::cout << clause << ' ' << positive << ' ' << negative << ' ' << pivot << '\n';
    }
}
