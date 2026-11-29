#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <random>
#include <vector>

namespace {
constexpr int inputCount = 11;
constexpr int gateCount = 18;
using Table = uint64_t;
struct Gate { bool isOr; int first; int second; };
using Circuit = std::array<Gate, gateCount>;

struct Problem {
    std::array<Table, inputCount> columns{};
    std::vector<unsigned> edgeMasks;
    std::vector<unsigned> covers;
    Table target = 0;
};

std::mt19937_64 rng(4834);

Table evaluate(const Problem &problem, const Circuit &circuit) {
    std::array<Table, inputCount + gateCount> wires;
    std::copy(problem.columns.begin(), problem.columns.end(), wires.begin());
    for (int i = 0; i < gateCount; ++i) {
        auto [isOr, a, b] = circuit[i];
        const Table left = wires[a], right = wires[b];
        wires[inputCount + i] = isOr ? left | right : left & right;
    }
    return wires.back();
}

Circuit seed(const Problem &problem) {
    Circuit circuit{};
    const unsigned cover = problem.covers[rng() % problem.covers.size()];
    std::array<std::vector<int>, inputCount> leaves;
    std::vector<int> centers;
    for (unsigned edge : problem.edgeMasks) {
        unsigned choices = cover & edge;
        if (__builtin_popcount(choices) == 2 && (rng() & 1)) choices &= choices - 1;
        int center = __builtin_ctz(choices);
        const int leaf = __builtin_ctz(edge ^ (1u << center));
        if (leaves[center].empty()) centers.push_back(center);
        leaves[center].push_back(leaf);
    }
    std::shuffle(centers.begin(), centers.end(), rng);
    for (int c : centers) {
        if (leaves[c].size() > 1) {
            std::shuffle(leaves[c].begin(), leaves[c].end(), rng);
            leaves[c].pop_back();
            break;
        }
    }
    int used = 0;
    auto append = [&](bool isOr, int lhs, int rhs) {
        circuit[used] = {isOr, lhs, rhs};
        return inputCount + used++;
    };
    std::vector<int> roots;
    for (int center : centers) {
        auto &ns = leaves[center];
        std::shuffle(ns.begin(), ns.end(), rng);
        while (ns.size() > 1) {
            int lhs = ns.back(); ns.pop_back();
            int rhs = ns.back(); ns.pop_back();
            ns.insert(ns.begin() + rng() % (ns.size() + 1), append(true, lhs, rhs));
        }
        roots.push_back(append(false, center, ns.front()));
    }
    while (roots.size() > 1) {
        std::shuffle(roots.begin(), roots.end(), rng);
        int lhs = roots.back(); roots.pop_back();
        int rhs = roots.back(); roots.pop_back();
        roots.push_back(append(true, lhs, rhs));
    }
    return circuit;
}

void alter(Circuit &circuit, int position) {
    auto &gate = circuit[position];
    const int allowed = inputCount + position;
    switch (rng() % 8) {
    case 0: gate.isOr = !gate.isOr; break;
    case 1: case 2: gate.first = rng() % allowed; break;
    case 3: case 4: gate.second = rng() % allowed; break;
    case 5: gate.first = rng() % allowed; gate.second = rng() % allowed; break;
    case 6: gate.first = gate.second; break;
    default: gate = {bool(rng() & 1), int(rng() % allowed), int(rng() % allowed)}; break;
    }
}

Problem readProblem() {
    Problem problem;
    int positives, negatives;
    std::cin >> positives >> negatives;
    problem.target = (Table{1} << positives) - 1;
    for (int j = 0; j < positives + negatives; ++j) {
        unsigned row;
        std::cin >> row;
        if (j < positives) problem.edgeMasks.push_back(row);
        for (int wire = 0; wire < inputCount; ++wire) {
            if (row >> wire & 1) problem.columns[wire] |= Table{1} << j;
        }
    }
    for (unsigned mask = 0; mask < (1u << inputCount); ++mask) {
        if (__builtin_popcount(mask) != 6) continue;
        if (std::all_of(problem.edgeMasks.begin(), problem.edgeMasks.end(),
                        [&](unsigned edge) { return (mask & edge) != 0; }))
            problem.covers.push_back(mask);
    }
    return problem;
}
}  // namespace

int main() {
    std::array<Problem, 4> problems;
    for (auto &p : problems) p = readProblem();
    if (!std::cin.good()) return 2;
    const auto deadline = std::chrono::steady_clock::now() + std::chrono::seconds(50);
    std::uniform_real_distribution<double> draw(0.0, 1.0);
    std::array<int, 4> best{33, 33, 33, 33};
    uint64_t moves = 0;
    for (unsigned restart = 0; std::chrono::steady_clock::now() < deadline; ++restart) {
        const auto deletion = restart % problems.size();
        const auto &problem = problems[deletion];
        Circuit circuit = seed(problem);
        const int missWeight = 1 + (restart / 4) % 5;
        const int rejectWeight = 1 + (restart / 20) % 3;
        auto loss = [&](Table value) {
            return missWeight * __builtin_popcountll(problem.target & ~value)
                 + rejectWeight * __builtin_popcountll(value & ~problem.target);
        };
        int score = loss(evaluate(problem, circuit));
        for (int step = 0; step < 5000; ++step) {
            const int i = rng() % gateCount, j = rng() % gateCount;
            const auto original = circuit[i], second = circuit[j];
            alter(circuit, i);
            if (i != j && rng() % 4 == 0) alter(circuit, j);
            const auto value = evaluate(problem, circuit);
            const auto candidate = loss(value);
            best[deletion] = std::min(best[deletion], __builtin_popcountll(value ^ problem.target));
            if (candidate == 0) {
                std::cout << deletion << '\n';
                for (auto [isOr, first, second] : circuit)
                    std::cout << (isOr ? "or" : "and") << ' ' << first << ' ' << second << '\n';
                return 0;
            }
            const double temp = 0.18 + 3 * (1 - double(step) / 5000);
            if (candidate <= score || draw(rng) < std::exp((score - candidate) / temp)) score = candidate;
            else { circuit[i] = original; circuit[j] = second; }
            ++moves;
        }
    }
    std::cout << "moves " << moves << ", closest errors";
    for (int x : best) std::cout << ' ' << x;
    std::cout << '\n';
    return 1;
}
