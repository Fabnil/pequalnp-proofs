#include "fixture.inc"

#include <bitset>
#include <functional>
#include <map>
#include <set>

namespace {
using Cell = std::pair<Word, Word>;
using Cells = std::vector<Cell>;
using Count = unsigned long long;
using SignatureBits = std::bitset<4096>;

unsigned fourPair(unsigned x, unsigned y) {
    if (x > y) std::swap(x, y);
    assert(x < y && y < 4);
    return 1U << ((x * (7 - x)) / 2 + y - x - 1);
}

unsigned operation(unsigned op, unsigned signature) {
    const auto a = signature & 1U, b = signature >> 1;
    switch (op) {
        case 0: return a & b;
        case 1: return a | b;
        case 2: return a & (1 ^ b);
        default: return b & (1 ^ a);
    }
}

unsigned collide(unsigned op, unsigned keep) {
    unsigned answer = 0;
    const auto image = [&](unsigned signature) {
        return ((signature & keep) << 1) | operation(op, signature);
    };
    for (unsigned x = 0; x < 4; ++x) {
        for (unsigned y = x + 1; y < 4; ++y) {
            if (image(x) == image(y)) answer |= fourPair(x, y);
        }
    }
    return answer;
}

Cells splitBy(const Cells &source, Word wire, Count &splits) {
    Cells output;
    splits += source.size();
    for (const auto &[yes, no] : source) {
        if ((yes & wire) && (no & wire)) output.emplace_back(yes & wire, no & wire);
        if ((yes & ~wire) && (no & ~wire)) output.emplace_back(yes & ~wire, no & ~wire);
    }
    return output;
}

unsigned blockedPatterns(const Cells &cells, Word a, Word b) {
    const std::array<Word, 4> masks{~a & ~b, a & ~b, ~a & b, a & b};
    unsigned bad = 0;
    for (const auto &[yes, no] : cells) {
        for (unsigned x = 0; x < 4; ++x) {
            assert(!((yes & masks[x]) && (no & masks[x])));
            for (unsigned y = x + 1; y < 4; ++y) {
                if (((yes & masks[x]) && (no & masks[y])) ||
                    ((yes & masks[y]) && (no & masks[x]))) {
                    bad |= fourPair(x, y);
                }
            }
        }
    }
    return bad;
}

unsigned signatureConflict(
    const std::array<SignatureBits, 4> &patterns,
    unsigned a, unsigned b,
    const std::function<const SignatureBits &(unsigned)> &cross
) {
    auto value = [&](unsigned s) { return ((s & 1U) << a) + ((s >> 1) << b); };
    unsigned bad = 0;
    for (unsigned x = 0; x < 4; ++x) {
        for (unsigned y = x + 1; y < 4; ++y) {
            const unsigned d = value(y) - value(x);
            if ((cross(d) & patterns[x]).any()) bad |= fourPair(x, y);
        }
    }
    return bad;
}

std::vector<unsigned> movesOf(const State &state, Word mask, const std::vector<bool> &linked,
                              unsigned a, unsigned b) {
    std::vector<unsigned> moves;
    const auto emitted = outputs(state.words[a], state.words[b], mask);
    for (unsigned op = 0; op < emitted.size(); ++op) {
        if (!emitted[op] || state.has(emitted[op])) continue;
        for (unsigned keep = 0; keep < 4; ++keep) {
            if (state.count - 1 + std::popcount(keep) > state.fuel) continue;
            const unsigned token = (a << 8) | (b << 4) | (op << 2) | keep;
            if (!linked[token]) moves.push_back(token);
        }
    }
    return moves;
}
} // namespace

int main() {
    Word table, mask;
    unsigned fuel, count;
    if (!(std::cin >> table >> mask >> fuel >> count)) return 2;
    const Word goal = canonical(table, mask), noGoal = goal ^ mask;
    const auto inputs = stock(mask);
    std::vector<State> states;
    std::vector<std::vector<bool>> linked;
    for (unsigned i = 0; i < count; ++i) {
        unsigned parent, token, links;
        std::cin >> parent >> token >> links;
        State state;
        if (parent) {
            assert(parent <= i);
            state = childOf(states.at(parent - 1), token, mask);
        } else {
            state.fuel = fuel;
            for (unsigned j = 0; j < inputs.size(); ++j) {
                if (token >> j & 1U) state.add(inputs[j]);
            }
        }
        assert(separates(state, 0, goal, noGoal));
        states.push_back(state);
        linked.emplace_back(1U << 12);
        for (unsigned j = 0; j < links; ++j) {
            unsigned move;
            std::cin >> move;
            linked.back().at(move) = true;
        }
    }
    Count feasible = 0, failed = 0, baseline = 0, baselineFailures = 0, pairs = 0, activeParents = 0;
    Count anyPairs = 0, bothKept = 0, noMixed = 0, mixed = 0, restSplits = 0, extraSplits = 0;
    Count prefixSplits = 0, prefixSets = 0, globallyDistinctSplits = 0, globallyDistinctMixed = 0;
    Count fullSignatureCount = 0, signPairChecks = 0;
    Count signatureRowBits = 0, signatureShifts = 0;
    std::array<Count, 65> histogram{};
    std::array<Count, 13> widthHistogram{};
    std::set<std::vector<Word>> restCache;
    std::set<std::tuple<Word, Word, std::vector<Word>>> pairCache;
    std::map<std::tuple<unsigned, unsigned, unsigned>, std::array<SignatureBits, 4>> patterns;
    const auto start = Clock::now();
    for (unsigned i = 0; i < count; ++i) {
        const State &state = states[i];
        if (!state.fuel) continue;
        bool active = false;
        std::map<unsigned, Cells> cached;
        cached.emplace(0, Cells{{goal, noGoal}});
        const std::function<const Cells &(unsigned)> part = [&](unsigned selected) -> const Cells & {
            if (auto found = cached.find(selected); found != cached.end()) return found->second;
            const auto last = std::bit_width(selected) - 1;
            const auto &previous = part(selected ^ (1U << last));
            return cached.emplace(selected, splitBy(previous, state.words[last], prefixSplits)).first->second;
        };
        assert(state.count <= 12);
        ++widthHistogram.at(state.count);
        const unsigned width = 1U << state.count;
        SignatureBits positives, negatives;
        for (Word rows = mask; rows; rows &= rows - 1) {
            const unsigned row = std::countr_zero(rows);
            unsigned sig = 0;
            for (unsigned j = 0; j < state.count; ++j) {
                sig |= ((state.words[j] >> row) & 1) << j;
            }
            signatureRowBits += state.count;
            ((goal >> row) & 1 ? positives : negatives).set(sig);
        }
        assert((positives & negatives).none());
        std::map<unsigned, SignatureBits> computedCross;
        const std::function<const SignatureBits &(unsigned)> cross = [&](unsigned delta) -> const SignatureBits & {
            if (auto found = computedCross.find(delta); found != computedCross.end()) return found->second;
            ++signatureShifts;
            return computedCross.emplace(delta, (positives & (negatives >> delta))
                                               | (negatives & (positives >> delta))).first->second;
        };
        unsigned parentPairs = 0;
        for (unsigned a = 0; a < state.count; ++a) {
            for (unsigned b = a + 1; b < state.count; ++b) {
                ++anyPairs;
                const auto moves = movesOf(state, mask, linked[i], a, b);
                if (moves.empty()) continue;
                const Word x = state.words[a], y = state.words[b];
                const bool needsPartition = std::any_of(moves.begin(), moves.end(),
                                                        [](auto token) { return (token & 3) != 3; });
                Cells cells;
                unsigned bad = 0;
                if (needsPartition) {
                    active = true;
                    ++parentPairs;
                    ++pairs;
                    cells = {{goal, noGoal}};
                    std::vector<Word> rest;
                    const auto before = restSplits;
                    for (unsigned j = 0; j < state.count; ++j) {
                        if (j == a || j == b) continue;
                        rest.push_back(state.words[j]);
                        cells = splitBy(cells, state.words[j], restSplits);
                    }
                    if (restCache.insert(rest).second) {
                        globallyDistinctSplits += restSplits - before;
                        globallyDistinctMixed += cells.size();
                    }
                    pairCache.emplace(x, y, std::move(rest));
                    const unsigned restMask = ((1U << state.count) - 1) ^ (1U << a) ^ (1U << b);
                    assert(cells == part(restMask));
                    mixed += cells.size();
                    ++histogram.at(cells.size());
                    noMixed += cells.empty();
                    bad = blockedPatterns(cells, x, y);
                    const auto patternKey = std::make_tuple(state.count, a, b);
                    auto [reused, fresh] = patterns.try_emplace(patternKey);
                    if (fresh) {
                        for (unsigned s = 0; s < width; ++s) {
                            const unsigned k = ((s >> a) & 1U) | (((s >> b) & 1U) << 1);
                            reused->second[k].set(s);
                        }
                    }
                    const unsigned bulkBad = signatureConflict(reused->second, a, b, cross);
                    assert(bulkBad == bad);
                }
                for (unsigned token : moves) {
                    const auto op = (token >> 2) & 3, keep = token & 3;
                    const State child = childOf(state, token, mask);
                    unsigned work = 0;
                    const bool ordinary = profileSeparation(child, 0, goal, noGoal, work);
                    ++feasible;
                    failed += !ordinary;
                    baseline += work;
                    if (!ordinary) baselineFailures += work;
                    bothKept += keep == 3;
                    const bool byBits = (bad & collide(op, keep)) == 0;
                    assert(byBits == ordinary);
                    if (keep == 3) continue;
                    State extra;
                    extra.add(outputs(x, y, mask)[op]);
                    if (keep & 1) extra.add(x);
                    if (keep & 2) extra.add(y);
                    bool good = true;
                    for (const auto &[p, n] : cells) {
                        unsigned steps = 0;
                        good = profileSeparation(extra, 0, p, n, steps);
                        extraSplits += steps;
                        if (!good) break;
                    }
                    assert(good == ordinary);
                }
            }
        }
        if (active) {
            ++activeParents;
            prefixSets += cached.size();
            std::set<unsigned> yesSignatures, noSignatures;
            for (Word rowMask = mask; rowMask; rowMask &= rowMask - 1) {
                const auto row = std::countr_zero(rowMask);
                unsigned pattern = 0;
                for (unsigned j = 0; j < state.count; ++j) {
                    pattern |= ((state.words[j] >> row) & 1) << j;
                }
                ((goal >> row) & 1 ? yesSignatures : noSignatures).insert(pattern);
            }
            fullSignatureCount += yesSignatures.size() + noSignatures.size();
            signPairChecks += std::min(yesSignatures.size(), noSignatures.size()) * (parentPairs + state.count);
        }
    }
    std::cout << "parents " << count << " active " << activeParents
              << " moves " << feasible << " failures " << failed << " keep_both " << bothKept
              << " baseline " << baseline << " failure_splits " << baselineFailures << '\n';
    std::cout << "structural_pairs " << anyPairs << " active_pairs " << pairs
              << " distinct_active_pairs " << pairCache.size() << " distinct_remainders " << restCache.size()
              << " mixed_cells " << mixed << " no_mixed " << noMixed << '\n';
    std::cout << "rest_splits " << restSplits << " extra_splits " << extraSplits
              << " grouped_total " << restSplits + extraSplits << " prefix_shared_splits " << prefixSplits
              << " prefix_shared_total " << prefixSplits + extraSplits << " prefix_masks " << prefixSets
              << " globally_distinct_splits " << globallyDistinctSplits
              << " globally_distinct_mixed " << globallyDistinctMixed << '\n';
    std::cout << "full_signatures " << fullSignatureCount << " candidate_signature_checks " << signPairChecks << '\n';
    std::cout << "bulk_pair_checks " << 6 * pairs << " bulk_cross_shifts " << signatureShifts
              << " transposed_row_bits " << signatureRowBits << " mask_pattern_groups " << patterns.size() << '\n';
    for (unsigned i = 0; i < widthHistogram.size(); ++i) {
        if (widthHistogram[i]) std::cout << "parent_wire_hist " << i << ' ' << widthHistogram[i] << '\n';
    }
    for (unsigned i = 0; i < histogram.size(); ++i) {
        if (histogram[i]) std::cout << "mixed_cells_hist " << i << ' ' << histogram[i] << '\n';
    }
    std::cout << "collision_masks:";
    for (unsigned op = 0; op < 4; ++op) {
        for (unsigned keep = 0; keep < 4; ++keep) std::cout << ' ' << collide(op, keep);
    }
    std::cout << "\nelapsed_ms " << std::chrono::duration_cast<std::chrono::milliseconds>(Clock::now() - start).count() << '\n';
}
