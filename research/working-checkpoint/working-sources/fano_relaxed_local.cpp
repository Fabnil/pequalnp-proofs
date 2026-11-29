#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <random>
#include <vector>

namespace {
constexpr int Inputs = 14;
constexpr int Budget = 27;
constexpr uint64_t Goal = (uint64_t{1} << 21) - 1;
constexpr uint64_t Markers = uint64_t{3} << 60;
struct Gate { bool disjunction; int first; int second; };
using Circuit = std::array<Gate, Budget>;
std::array<uint64_t, Inputs> columns;
std::mt19937_64 randomEngine(4650);

uint64_t meet(uint64_t x, uint64_t y) {
    const uint64_t linear = (x & (y << 2)) | ((x << 2) & y);
    return (x & y & ~Markers) | (linear & Markers);
}

uint64_t evaluate(const Circuit &circuit) {
    std::array<uint64_t, Inputs + Budget> wires{};
    std::copy(columns.begin(), columns.end(), wires.begin());
    for (int i = 0; i < Budget; ++i) {
        const auto [disjunction, a, b] = circuit[i];
        const uint64_t x = wires[a], y = wires[b];
        wires[Inputs + i] = disjunction ? x | y : meet(x, y);
    }
    return wires.back();
}

Circuit stars(int side, bool omitPair) {
    Circuit circuit{};
    std::array<int, 7> centers{0, 1, 2, 3, 4, 5, 6};
    std::shuffle(centers.begin(), centers.end(), randomEngine);
    int used = 0;
    int output = -1;
    auto append = [&](bool disjunction, int a, int b) {
        circuit[used] = {disjunction, a, b};
        return Inputs + used++;
    };
    for (int u : centers) {
        std::vector<int> neighbor;
        for (int v = 0; v < 7; ++v) {
            const int off = (7 + (side == 0 ? u - v : v - u)) % 7;
            if ((off == 0 || off == 1 || off == 3) && !(omitPair && u == 0 && v == 0))
                neighbor.push_back(v + 7 * (1 - side));
        }
        std::shuffle(neighbor.begin(), neighbor.end(), randomEngine);
        int neck = append(true, neighbor[0], neighbor[1]);
        if (neighbor.size() == 3)
            neck = append(true, neck, neighbor[2]);
        else
            append(true, neighbor[0], u + 7*side);  // One available gate in the omitted-edge seed.
        const int star = append(false, neck, u + 7*side);
        output = output < 0 ? star : append(true, output, star);
    }
    return circuit;
}

void alter(Circuit &circuit, int i) {
    Gate &g = circuit[i];
    const int allowed = Inputs + i;
    const int mode = randomEngine() % 5;
    if (mode == 0) {
        if (i != 0) g.disjunction = !g.disjunction;
        return;
    }
    if (mode == 1 || mode >= 3) {
        int replacement = randomEngine() % (allowed - 1);
        g.first = replacement + (replacement >= g.second);
    }
    if (mode >= 2) {
        int replacement = randomEngine() % (allowed - 1);
        g.second = replacement + (replacement >= g.first);
    }
    if (mode == 4 && i != 0)
        g.disjunction = (randomEngine() & 1) != 0;
}

struct Score {
    int ordinary;
    int marked;
    int edge;
};
Score score(uint64_t v) {
    const uint64_t delta = v ^ Goal;
    return {__builtin_popcountll(delta & ~(Markers | 1)),
            __builtin_popcountll(delta & Markers), int(delta & 1)};
}
int energy(Score v, int mode) {
    const int edge = mode == 0 ? 4 : mode == 1 ? 2 : 10;
    const int marked = mode == 2 ? 4 : 3;
    return 3*v.ordinary + marked*v.marked + edge*v.edge;
}
}  // namespace

int main() {
    for (uint64_t &x : columns)
        if (!(std::cin >> x)) return 2;
    const auto deadline = std::chrono::steady_clock::now() + std::chrono::seconds(90);
    uint64_t moves = 0;
    int bestDistance = 63;
    int bestMarkedOnExact = 2;
    std::uniform_real_distribution<double> sample(0.0, 1.0);
    for (unsigned restart = 0; std::chrono::steady_clock::now() < deadline; ++restart) {
        Circuit now = stars(restart % 2, restart % 4 >= 2);
        auto after = score(evaluate(now));
        int loss = energy(after, restart % 3);
        for (int j = 0; j < 3600; ++j) {
            const int i = randomEngine() % Budget;
            const int x = randomEngine() % Budget;
            const Gate before = now[i], spare = now[x];
            alter(now, i);
            if (x != i && (randomEngine() % 4 == 0)) alter(now, x);
            const auto cand = score(evaluate(now));
            const int candidateLoss = energy(cand, restart % 3);
            const int dist = cand.ordinary + cand.edge + cand.marked;
            bestDistance = std::min(dist, bestDistance);
            if (cand.ordinary + cand.edge == 0 && cand.marked < bestMarkedOnExact) {
                bestMarkedOnExact = cand.marked;
                std::cout << "Exact ordinary tests, remaining marks " << cand.marked << '\n';
            }
            if (dist == 0) {
                for (const auto &g : now)
                    std::cout << (g.disjunction ? "or" : "and") << ' ' << g.first << ' ' << g.second << '\n';
                return 0;
            }
            const double temp = 0.23 + 2.5 * (1.0 - double(j)/3600.0);
            if (candidateLoss <= loss || sample(randomEngine) < std::exp((loss-candidateLoss)/temp))
                loss = candidateLoss;
            else {
                now[i] = before;
                now[x] = spare;
            }
            ++moves;
        }
    }
    std::cout << "Moves " << moves << ", smallest number of errors " << bestDistance
              << ", marks left on exact ordinary tests " << bestMarkedOnExact << '\n';
    return 1;
}
