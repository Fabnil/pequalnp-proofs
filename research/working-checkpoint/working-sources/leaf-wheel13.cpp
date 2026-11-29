#include <algorithm>
#include <array>
#include <bit>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <random>

namespace {
constexpr int input_count = 8;
constexpr int gate_count = 13;
using Mask = std::uint32_t;

struct Gate {
    bool join;
    int left;
    int right;
};

using Candidate = std::array<Gate, gate_count>;
constexpr std::array<Gate, gate_count + 1> known{{
    {true, 0, 2}, {true, 6, 7}, {true, 8, 9}, {false, 5, 10},
    {true, 1, 3}, {true, 12, 7}, {false, 6, 13}, {true, 0, 1},
    {true, 4, 7}, {false, 15, 16}, {false, 4, 7}, {true, 11, 14},
    {true, 17, 18}, {true, 19, 20},
}};

constexpr std::array<int, 12> positives{{17, 18, 33, 36, 66, 72, 96, 129, 130, 144, 160, 192}};

bool incident(int input) {
    return std::any_of(positives.begin(), positives.end(), [input](int edge) {
        return (input & edge) == edge;
    });
}

struct Tests {
    std::array<Mask, input_count> wires{};
    Mask target = 0;

    Tests() {
        unsigned test = 0;
        for (int input : positives) add(input, test++, true);
        for (int input = 0; input < 256; ++input) {
            if (incident(input)) continue;
            bool maximal = true;
            for (int bit = 0; bit < input_count; ++bit) {
                if (input & (1 << bit)) continue;
                if (!incident(input | (1 << bit))) maximal = false;
            }
            if (maximal) add(input, test++, false);
        }
    }

    void add(int input, unsigned test, bool positive) {
        const Mask bit = 1U << test;
        if (positive) target |= bit;
        for (int i = 0; i < input_count; ++i) {
            if (input & (1 << i)) wires[i] |= bit;
        }
    }

    Mask errors(Candidate const &circuit) const {
        std::array<Mask, input_count + gate_count> value;
        std::copy(wires.begin(), wires.end(), value.begin());
        for (int i = 0; i < gate_count; ++i) {
            auto g = circuit[i];
            const auto a = value[g.left], b = value[g.right];
            value[input_count + i] = g.join ? (a | b) : (a & b);
        }
        return value.back() ^ target;
    }
};

Candidate remove(int gate, bool right) {
    Candidate result;
    const auto removed = known[gate];
    const int replacement = right ? removed.right : removed.left;
    const int omitted = input_count + gate;
    const auto rename = [=](int old) {
        if (old == omitted) return replacement;
        return old - (old > omitted);
    };
    int next = 0;
    for (int j = 0; j < int(known.size()); ++j) {
        if (j == gate) continue;
        auto g = known[j];
        result[next++] = {g.join, rename(g.left), rename(g.right)};
    }
    return result;
}

void mutate(Candidate &circuit, std::mt19937 &random) {
    const int gate = random() % gate_count;
    const int previous = gate + input_count;
    const int choice = random() % 8;
    auto &g = circuit[gate];
    if (choice < 3) g.left = random() % previous;
    else if (choice < 6) g.right = random() % previous;
    else if (choice == 6) g.join = !g.join;
    else g = {bool(random() % 2), int(random() % previous), int(random() % previous)};
}
}

int main() {
    std::mt19937 random(29220);
    const Tests tests;
    unsigned best = 100;
    Candidate best_candidate = remove(0, false);
    for (unsigned restart = 0; restart < 400; ++restart) {
        Candidate current = random() % 2 ? best_candidate : remove(random() % gate_count, random() % 2);
        const Mask weighted = random() & ((1U << 19) - 1);
        auto score = [weighted](Mask error) { return std::popcount(error) + std::popcount(error & weighted); };
        int current_score = score(tests.errors(current));
        for (unsigned step = 0; step < 25000; ++step) {
            auto next = current;
            mutate(next, random);
            if (random() % 8 == 0) mutate(next, random);
            const Mask error = tests.errors(next);
            const unsigned count = std::popcount(error);
            if (count < best) {
                best = count;
                best_candidate = next;
                std::cerr << restart << ' ' << step << ' ' << best << '\n';
            }
            if (!error) {
                for (auto g : next) {
                    std::cout << (g.join ? "or" : "and") << ' ' << g.left << ' ' << g.right << '\n';
                }
                return 0;
            }
            const int next_score = score(error);
            const double temperature = 0.16 + 1.3 * (25000 - step) / 25000.0;
            if (next_score <= current_score ||
                random() % 10000 < 10000.0 * std::exp((current_score - next_score) / temperature)) {
                current = next;
                current_score = next_score;
            }
        }
    }
}
