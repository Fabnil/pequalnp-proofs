#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>

namespace {
using Word = uint64_t;
constexpr Word goal = 0xffffffff00000000ULL;
constexpr unsigned node_limit = 2000000;

uint32_t sep(Word word) { return static_cast<uint32_t>(word ^ (word >> 32)); }

bool separates(const std::array<Word, 12>& wires, unsigned size, unsigned i, Word group) {
    if ((group & goal) == 0 || (group & ~goal) == 0) return true;
    if (i == size) return false;
    return separates(wires, size, i + 1, group & wires[i]) &&
           separates(wires, size, i + 1, group & ~wires[i]);
}

struct Score {
    bool full_cuts = false;
    unsigned nodes = 0;
    bool stopped = false;

    bool dfs(const std::array<Word, 12>& wires, unsigned size, unsigned fuel, unsigned extra) {
        if (++nodes >= node_limit) { stopped = true; return false; }
        if (size == 1) return wires[0] == goal || wires[0] == ~goal;
        if (fuel == 0) return false;
        if (full_cuts && fuel >= 2 && !separates(wires, size, 0, ~Word{0})) return false;
        for (unsigned a = 0; a < size; ++a) {
            for (unsigned b = a + 1; b < size; ++b) {
                std::array<Word, 12> rest{};
                unsigned count = 0;
                uint32_t cut = 0;
                for (unsigned i = 0; i < size; ++i) {
                    if (i == a || i == b) continue;
                    rest[count++] = wires[i];
                    cut |= sep(wires[i]);
                }
                Word x = wires[a], y = wires[b];
                for (Word z : {x & y, x | y, x & ~y, y & ~x}) {
                    if (std::find(wires.begin(), wires.begin() + size, z) != wires.begin() + size) continue;
                    const uint32_t covered = cut | sep(z);
                    for (unsigned keeps = 0; keeps < 4; ++keeps) {
                        auto inserted = static_cast<unsigned>(__builtin_popcount(keeps));
                        if (inserted > extra) continue;
                        uint32_t all = covered;
                        unsigned end = count;
                        rest[end++] = z;
                        if (keeps & 1) { all |= sep(x); rest[end++] = x; }
                        if (keeps & 2) { all |= sep(y); rest[end++] = y; }
                        if (all != 0xffffffff) continue;
                        if (dfs(rest, end, fuel - 1, extra - inserted)) return true;
                        if (stopped) return false;
                    }
                }
            }
        }
        return false;
    }

    bool run(const std::array<Word, 12>& roots, unsigned n, unsigned fuel) {
        for (unsigned mask = 1; mask < (1U << n); ++mask) {
            std::array<Word, 12> input{};
            unsigned count = 0;
            uint32_t cut = 0;
            for (unsigned i = 0; i < n; ++i) {
                if (!(mask >> i & 1)) continue;
                input[count++] = roots[i];
                cut |= sep(roots[i]);
            }
            if (cut != 0xffffffff || count > fuel + 1) continue;
            if (dfs(input, count, fuel, fuel + 1 - count)) return true;
            if (stopped) break;
        }
        return false;
    }
};
}

int main(int argc, char**) {
    unsigned key, n, fuel;
    while (std::cin >> key >> n >> fuel) {
        if (n < 2 || n > 5 || fuel > 10) return 2;
        std::array<Word, 12> roots{};
        for (unsigned i = 0; i < n; ++i) std::cin >> roots[i];
        Score score;
        score.full_cuts = argc > 1;
        const bool hit = score.run(roots, n, fuel);
        std::cout << key << ' ' << score.nodes << ' ' << (hit ? "hit" : score.stopped ? "limit" : "reject") << '\n';
    }
}
