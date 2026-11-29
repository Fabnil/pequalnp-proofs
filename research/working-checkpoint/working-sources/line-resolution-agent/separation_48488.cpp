#define main existing_numerical_search_main
#include "../restricted_binary_search.cpp"
#undef main

#include <bit>
#include <cassert>
#include <limits>

namespace {
struct Move {
    Word added;
    unsigned dropped;
    unsigned work;
    State child;
};

struct PairCoverage {
    unsigned code;
    unsigned difference;
    std::vector<unsigned> hits;
};

bool profileSeparation(const State &state, unsigned next, Word yes, Word no, unsigned &work) {
    if (!(yes && no)) return true;
    if (next == state.count) return false;
    ++work;
    const Word word = state.words[next];
    return profileSeparation(state, next + 1, yes & word, no & word, work) &&
           profileSeparation(state, next + 1, yes & ~word, no & ~word, work);
}

bool pairAgrees(const State &state, unsigned positive, unsigned negative, unsigned &checked) {
    for (unsigned i = 0; i < state.count; ++i) {
        ++checked;
        const Word word = state.words[i];
        if (((word >> positive) ^ (word >> negative)) & 1) return false;
    }
    return true;
}

State childOf(const State &state, unsigned token, Word mask) {
    const unsigned a = token >> 8, b = (token >> 4) & 15, op = (token >> 2) & 3, keep = token & 3;
    assert(state.fuel && a < b && b < state.count);
    const Word added = outputs(state.words[a], state.words[b], mask)[op];
    assert(added && !state.has(added));
    State child;
    child.fuel = state.fuel - 1;
    for (unsigned k = 0; k < state.count; ++k) {
        if (k == a && !(keep & 1)) continue;
        if (k == b && !(keep & 2)) continue;
        child.add(state.words[k]);
    }
    child.add(added);
    child.sort();
    assert(child.count <= state.fuel);
    return child;
}

std::vector<PairCoverage> candidates(const State &state, const std::vector<Move> &failures,
                                     Word positiveRows, Word negativeRows) {
    std::array<unsigned, 64> signature{};
    for (unsigned k = 0; k < state.count; ++k) {
        Word ones = state.words[k];
        while (ones) {
            signature[std::countr_zero(ones)] |= (1U << k);
            ones &= ones - 1;
        }
    }
    std::vector<std::vector<unsigned>> byDrop(1U << state.count);
    for (unsigned i = 0; i < failures.size(); ++i) byDrop[failures[i].dropped].push_back(i);

    std::vector<PairCoverage> pairs;
    for (Word p = positiveRows; p; p &= p - 1) {
        const unsigned positive = std::countr_zero(p);
        for (Word n = negativeRows; n; n &= n - 1) {
            const unsigned negative = std::countr_zero(n);
            const unsigned difference = signature[positive] ^ signature[negative];
            assert(difference);
            const unsigned count = std::popcount(difference);
            if (count > 2) continue;

            PairCoverage coverage{positive + 64 * negative, difference, {}};
            const auto collect = [&](unsigned dropped) {
                for (unsigned i : byDrop[dropped]) {
                    const Word added = failures[i].added;
                    if (!(((added >> positive) ^ (added >> negative)) & 1)) coverage.hits.push_back(i);
                }
            };
            collect(difference);
            if (count == 1) {
                for (unsigned k = 0; k < state.count; ++k) {
                    if (!(difference & (1U << k))) collect(difference | (1U << k));
                }
            }
            if (!coverage.hits.empty()) pairs.push_back(std::move(coverage));
        }
    }
    return pairs;
}

struct Choice { unsigned code, difference, covered, work; };

std::vector<Choice> greedy(const std::vector<Move> &failures, const std::vector<PairCoverage> &pairs) {
    std::vector<bool> covered(failures.size());
    std::vector<Choice> result;
    unsigned remaining = failures.size();
    while (remaining) {
        unsigned bestIndex = 0, bestWork = 0, bestCount = 0;
        for (unsigned j = 0; j < pairs.size(); ++j) {
            unsigned count = 0, work = 0;
            for (unsigned i : pairs[j].hits) {
                if (!covered[i]) {
                    ++count;
                    work += failures[i].work;
                }
            }
            if (std::tie(work,count) > std::tie(bestWork,bestCount)) {
                bestIndex = j;
                bestWork = work;
                bestCount = count;
            }
        }
        assert(bestCount);
        const auto &pair = pairs[bestIndex];
        for (unsigned i : pair.hits) covered[i] = true;
        result.push_back({pair.code, pair.difference, bestCount, bestWork});
        remaining -= bestCount;
    }
    return result;
}

struct Profile {
    unsigned testedPairs = 0;
    unsigned testedWords = 0;
    unsigned covered = 0;
    unsigned work = 0;
    void add(const Profile &other) {
        testedPairs += other.testedPairs;
        testedWords += other.testedWords;
        covered += other.covered;
        work += other.work;
    }
};

Profile profilePairs(const std::vector<Move> &moves, const std::vector<Choice> &choices, unsigned limit) {
    Profile result;
    for (const Move &move : moves) {
        const unsigned count = std::min<unsigned>(choices.size(), limit);
        for (unsigned i = 0; i < count; ++i) {
            ++result.testedPairs;
            const unsigned code = choices[i].code;
            if (pairAgrees(move.child, code & 63, code >> 6, result.testedWords)) {
                ++result.covered;
                result.work += move.work;
                break;
            }
        }
    }
    return result;
}
} // namespace

int main() {
    Word table, mask;
    unsigned fuel, nodeCount;
    if (!(std::cin >> table >> mask >> fuel >> nodeCount)) return 2;
    const Word goal = canonical(table, mask);
    const auto initial = stock(mask);
    std::vector<State> states;
    std::vector<std::vector<bool>> linked;
    std::array<Profile, 8> summary{};
    unsigned failed = 0, feasible = 0, totalWork = 0, failureWork = 0, allChoices = 0;
    const auto start = Clock::now();
    for (unsigned i = 0; i < nodeCount; ++i) {
        unsigned parent, token, links;
        std::cin >> parent >> token >> links;
        State state;
        if (parent == 0) {
            state.fuel = fuel;
            for (unsigned k = 0; k < initial.size(); ++k) {
                if (token & (1U << k)) state.add(initial[k]);
            }
        } else {
            assert(parent <= i);
            state = childOf(states.at(parent - 1), token, mask);
        }
        states.push_back(state);
        linked.emplace_back(1U << 12);
        for (unsigned j = 0; j < links; ++j) {
            unsigned move;
            std::cin >> move;
            linked.back().at(move) = true;
        }
        assert(separates(state, 0, goal, mask ^ goal));
    }

    for (unsigned i = 0; i < states.size(); ++i) {
        const State &state = states[i];
        std::vector<Move> moves, failures;
        if (state.fuel) {
            for (unsigned a = 0; a < state.count; ++a) {
                for (unsigned b = a + 1; b < state.count; ++b) {
                    const auto words = outputs(state.words[a], state.words[b], mask);
                    for (unsigned op = 0; op < words.size(); ++op) {
                        if (!words[op] || state.has(words[op])) continue;
                        for (unsigned keep = 0; keep < 4; ++keep) {
                            if (state.count - 1 + std::popcount(keep) > state.fuel) continue;
                            const unsigned token = (a << 8) | (b << 4) | (op << 2) | keep;
                            if (linked[i][token]) continue;
                            const State child = childOf(state, token, mask);
                            const unsigned dropped = ((keep & 1) ? 0 : (1U << a)) |
                                                     ((keep & 2) ? 0 : (1U << b));
                            unsigned work = 0;
                            const bool good = profileSeparation(child, 0, goal, mask ^ goal, work);
                            totalWork += work;
                            moves.push_back({words[op], dropped, work, child});
                            if (!good) {
                                failureWork += work;
                                failures.push_back(moves.back());
                            }
                        }
                    }
                }
            }
        }

        const auto choices = greedy(failures, candidates(state, failures, goal, mask ^ goal));
        assert(profilePairs(moves, choices, choices.size()).covered == failures.size());
        for (unsigned k = 0; k < summary.size(); ++k) summary[k].add(profilePairs(moves, choices, k + 1));
        feasible += moves.size();
        failed += failures.size();
        allChoices += choices.size();
        std::cout << i << ' ' << moves.size() << ' ' << failures.size();
        for (const Choice &c : choices) {
            std::cout << ' ' << c.code << ',' << c.difference << ',' << c.covered << ',' << c.work;
        }
        std::cout << '\n';
    }

    std::cerr << "parents=" << states.size() << " feasible_unlinked=" << feasible << " failed=" << failed
              << " all_choices=" << allChoices << " total_partitions=" << totalWork
              << " failure_partitions=" << failureWork << '\n';
    for (unsigned k = 0; k < summary.size(); ++k) {
        const Profile &p = summary[k];
        std::cerr << "top=" << k + 1 << " covered=" << p.covered << " partition_work=" << p.work
                  << " pair_checks=" << p.testedPairs << " word_checks=" << p.testedWords << '\n';
    }
    std::cerr << "elapsed_ms=" << std::chrono::duration_cast<std::chrono::milliseconds>(Clock::now() - start).count() << '\n';
}
