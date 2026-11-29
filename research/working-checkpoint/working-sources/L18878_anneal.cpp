#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <random>
#include <vector>

namespace {
constexpr int inputCount = 17;
constexpr int gateCount = 28;
constexpr int positiveCount = 24;
constexpr int testCount = 177;
constexpr uint64_t positiveMask = (uint64_t{1} << positiveCount) - 1;
using Table = std::array<uint64_t, 3>;
struct Gate { bool isOr; int first; int second; };
using Circuit = std::array<Gate, gateCount>;
std::array<Table, inputCount> columns{};
std::array<std::vector<int>, 6> neighborhoods;
std::mt19937_64 rng(18878);

Table evaluate(const Circuit &circuit) {
    std::array<Table, inputCount + gateCount> wires;
    std::copy(columns.begin(), columns.end(), wires.begin());
    for (int i = 0; i < gateCount; ++i) {
        auto [isOr, a, b] = circuit[i];
        for (int word = 0; word < 3; ++word) {
            const uint64_t left = wires[a][word], right = wires[b][word];
            wires[inputCount + i][word] = isOr ? left | right : left & right;
        }
    }
    return wires.back();
}

Circuit seed() {
    Circuit circuit{};
    std::array<int, 6> centers{0, 1, 2, 3, 4, 5};
    std::shuffle(centers.begin(), centers.end(), rng);
    int used = 0;
    auto append = [&](bool isOr, int lhs, int rhs) {
        circuit[used] = {isOr, lhs, rhs};
        return inputCount + used++;
    };
    std::vector<int> terms;
    for (int center : centers) {
        auto leaves = neighborhoods[center];
        std::shuffle(leaves.begin(), leaves.end(), rng);
        if (center == centers.front()) leaves.pop_back();
        while (leaves.size() > 1) {
            int lhs = leaves.back(); leaves.pop_back();
            int rhs = leaves.back(); leaves.pop_back();
            leaves.insert(leaves.begin() + rng() % (leaves.size() + 1), append(true, lhs, rhs));
        }
        terms.push_back(append(false, center, leaves.front()));
    }
    while (terms.size() > 1) {
        std::shuffle(terms.begin(), terms.end(), rng);
        int lhs = terms.back(); terms.pop_back();
        int rhs = terms.back(); terms.pop_back();
        terms.push_back(append(true, lhs, rhs));
    }
    return circuit;
}

void alter(Circuit &circuit, int i) {
    auto &gate = circuit[i];
    int allowed = inputCount + i;
    switch (rng() % 7) {
    case 0: gate.isOr = !gate.isOr; break;
    case 1: case 2: gate.first = rng() % allowed; break;
    case 3: case 4: gate.second = rng() % allowed; break;
    case 5: gate.first = rng() % allowed; gate.second = rng() % allowed; break;
    default: gate = {bool(rng() & 1), int(rng() % allowed), int(rng() % allowed)}; break;
    }
}

int loss(Table value, int missWeight, int excessWeight) {
    const int missed = __builtin_popcountll(positiveMask & ~value[0]);
    const int excess = __builtin_popcountll(~positiveMask & value[0])
                     + __builtin_popcountll(value[1]) + __builtin_popcountll(value[2]);
    return missWeight * missed + excessWeight * excess;
}
}  // namespace

int main() {
    for (int j = 0; j < testCount; ++j) {
        unsigned row;
        if (!(std::cin >> row)) return 2;
        for (int w = 0; w < inputCount; ++w) {
            if ((row >> w) & 1) columns[w][j / 64] |= uint64_t{1} << (j % 64);
        }
        if (j < positiveCount) {
            int center = __builtin_ctz(row & 63);
            int neighbor = __builtin_ctz(row & ~63u);
            neighborhoods[center].push_back(neighbor);
        }
    }
    std::uniform_real_distribution<double> draw(0.0, 1.0);
    auto deadline = std::chrono::steady_clock::now() + std::chrono::seconds(48);
    unsigned best = testCount;
    uint64_t moves = 0;
    for (unsigned restart = 0; std::chrono::steady_clock::now() < deadline; ++restart) {
        Circuit current = seed();
        int missWeight = 2 + restart % 7, excessWeight = 1 + restart % 3;
        int score = loss(evaluate(current), missWeight, excessWeight);
        for (int step = 0; step < 4500; ++step) {
            const int i = rng() % gateCount, j = rng() % gateCount;
            auto original = current[i], other = current[j];
            alter(current, i);
            if (i != j && rng() % 3 == 0) alter(current, j);
            auto table = evaluate(current);
            const int candidate = loss(table, missWeight, excessWeight);
            const unsigned errors = loss(table, 1, 1);
            best = std::min(best, errors);
            if (errors == 0) {
                for (auto [isOr, first, second] : current)
                    std::cout << (isOr ? "or" : "and") << ' ' << first << ' ' << second << '\n';
                return 0;
            }
            double temp = 0.18 + 2.8 * (1.0 - double(step) / 4500.0);
            if (candidate <= score || draw(rng) < std::exp((score - candidate) / temp)) score = candidate;
            else { current[i] = original; current[j] = other; }
            ++moves;
        }
    }
    std::cout << "moves " << moves << ", closest number of test errors " << best << '\n';
    return 1;
}
