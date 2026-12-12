#include <algorithm>
#include <array>
#include <bit>
#include <cstdio>
#include <cstdlib>
#include <vector>

constexpr int length = 8;
constexpr int queueBits = 5;
constexpr int delta = length - queueBits;
constexpr int half = 1 << (queueBits - 1);
constexpr int states = 2 << queueBits;

int upper(int state, int sign) {
    int control = state >> queueBits;
    int queue = state & ((1 << queueBits) - 1);
    if ((queue >> (queueBits - 1)) == sign) return half * control + (queue & (half - 1));
    return half * (1 - sign) + (half - 1) * control;
}

int appended(int stateUpper, int scalar, unsigned taps) {
    return scalar ^ (std::popcount(unsigned(stateUpper) & taps) & 1);
}

int letter(int state, int sign, int scalar, unsigned taps) {
    int stateUpper = upper(state, sign);
    return 2 * stateUpper + appended(stateUpper, scalar, taps);
}

struct Run {
    bool equalFirstSamples;
    bool survives;
    bool earlyPasses;
    std::vector<int> image;
};

Run runSummary(int sign, int word, unsigned taps) {
    bool equalSamples = true;
    bool survives = true;
    int uniformMatching = sign * (2 * half - 1);
    int uniformOpposite = (1 - sign) * half + sign * (half - 1);
    for (int slot = 0; slot < delta; ++slot) {
        equalSamples &= ((word >> slot) & 1) == (word & 1);
        survives &= appended(uniformMatching, (word >> slot) & 1, taps) == sign;
    }
    bool earlyPasses = appended(uniformOpposite, (word >> delta) & 1, taps) == 1 - sign;
    std::vector<int> image;
    for (int input = 0; input < states; ++input) {
        int state = input;
        for (int slot = 0; slot < length; ++slot) {
            state = letter(state, sign, (word >> slot) & 1, taps);
        }
        int end = upper(state, 1 - sign);
        if (!image.empty() && end < image.back()) std::abort();
        if (image.empty() || end != image.back()) image.push_back(end);
    }
    if (image.size() > std::size_t(2 + survives + earlyPasses)) std::abort();
    return {equalSamples, survives, earlyPasses, image};
}

int bridgeRank(const std::vector<int>& first, int nextWord, unsigned taps) {
    int previous = -1;
    int rank = 0;
    for (int stateUpper : first) {
        int state = 2 * stateUpper + appended(stateUpper, nextWord & 1, taps);
        for (int slot = 1; slot < length; ++slot) {
            state = letter(state, 1, (nextWord >> slot) & 1, taps);
        }
        int end = upper(state, 0);
        if (end < previous) std::abort();
        if (end != previous) {
            previous = end;
            ++rank;
        }
    }
    return rank;
}

int main() {
    std::array<int,2> forbiddenModePairs{};
    std::array<int,2> injectiveModePairs{};
    for (unsigned taps = 0; taps < 2 * half; ++taps) {
        int controlTap = (taps & half) != 0;
        std::vector<Run> left, right;
        for (int word = 0; word < (1 << length); ++word) {
            left.push_back(runSummary(0, word, taps));
            right.push_back(runSummary(1, word, taps));
        }
        for (const Run& first : left) {
            if (!first.equalFirstSamples || first.survives == first.earlyPasses) continue;
            for (int word = 0; word < (1 << length); ++word) {
                const Run& second = right[word];
                if (!second.equalFirstSamples || second.survives == second.earlyPasses) continue;
                int rank = bridgeRank(first.image, word, taps);
                if ((first.survives ^ second.survives) != bool(controlTap)) {
                    ++forbiddenModePairs[controlTap];
                    if (rank > 2) std::abort();
                } else if (rank == 3) {
                    ++injectiveModePairs[controlTap];
                }
            }
        }
    }
    for (int controlTap : {0, 1}) {
        std::printf("control tap %d: forbidden mode pairs %d, allowed pairs with actual rank three %d\n",
                    controlTap, forbiddenModePairs[controlTap], injectiveModePairs[controlTap]);
    }
}
