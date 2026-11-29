#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <vector>
#include <unistd.h>

using Mask = std::uint32_t;
constexpr int n = 31;
constexpr int omitted = 12;
constexpr Mask full = (Mask(1) << n) - 1;
constexpr Mask incidence = 1141899472;
using Shapes = std::array<std::vector<Mask>, n>;

Mask bit(int i) { return Mask(1) << i; }
int size(Mask x) { return std::popcount(x); }
int first(Mask x) { return std::countr_zero(x); }
Mask shift(Mask x, int t) { return ((x << t) & full) | (x >> (n - t)); }

struct Counts {
    unsigned long area = 0;
    unsigned long everyPair = 0;
    unsigned long degreeExclusion = 0;
    unsigned long independentExclusion = 0;
    unsigned long candidates = 0;
    unsigned long solutions = 0;
    int minGaps = n;
};

std::array<Counts, 9> stats;
bool printedExample = false;

bool canonical(Mask a) {
    for (Mask left = a & ~Mask(1); left; left &= left - 1)
        if (shift(a, n - first(left)) < a) return false;
    return true;
}

bool freeOfFullShape(Mask subset, int added, const Shapes& shapes) {
    for (Mask shape : shapes[added])
        if ((subset & shape) == shape) return false;
    return true;
}

bool extend(Mask u, Mask remaining, int count, Mask forbidden, const Shapes& shapes, Mask& witness) {
    if (count == omitted) {
        witness = u;
        return true;
    }
    while (size(remaining) >= omitted - count) {
        int t = first(remaining);
        remaining &= ~bit(t);
        Mask next = u | bit(t);
        if (freeOfFullShape(next, t, shapes) &&
            extend(next, remaining & ~shift(forbidden, t), count + 1, forbidden, shapes, witness))
            return true;
    }
    return false;
}

void testBase(Mask a, Mask b, int rows, int cols) {
    if (!canonical(a)) return;
    auto& c = stats[rows];
    ++c.area;
    std::vector<Mask> larger;
    Mask gaps = 0;
    for (int d = 0; d < n; ++d) {
        if (incidence & bit(d)) continue;
        Mask carriers = a & shift(b, (n - d) % n);
        int count = size(carriers);
        if (count < 2) return;
        if (count == 2) {
            int x = first(carriers);
            int y = first(carriers & (carriers - 1));
            gaps |= bit(std::min(y - x, n - (y - x)));
        } else {
            larger.push_back(carriers);
        }
    }
    ++c.everyPair;
    int gapCount = size(gaps);
    c.minGaps = std::min(c.minGaps, gapCount);
    if (!printedExample) {
        printedExample = true;
        std::cout << "example A=" << a << " B=" << b << " (" << rows << "x" << cols
                  << ") gap_mask=" << gaps << " pair_gaps=" << gapCount << '\n';
    }
    if (2 * (15 - gapCount) < omitted - 1) {
        ++c.degreeExclusion;
        return;
    }
    Mask forbidden = 0;
    for (; gaps; gaps &= gaps - 1) {
        int d = first(gaps);
        forbidden |= bit(d) | bit(n - d);
    }
    Mask witness = 0;
    if (!extend(1, full & ~1u & ~forbidden, 1, forbidden, Shapes{}, witness)) {
        ++c.independentExclusion;
        return;
    }
    ++c.candidates;
    Shapes shapes;
    for (Mask carriers : larger) {
        for (int t = 0; t < n; ++t) {
            Mask shape = shift(carriers, t);
            for (Mask left = shape; left; left &= left - 1)
                shapes[first(left)].push_back(shape);
        }
    }
    if (extend(1, full & ~1u & ~forbidden, 1, forbidden, shapes, witness)) {
        ++c.solutions;
        std::cout << "SOLUTION A=" << a << " B=" << b << " T=" << (full ^ witness) << '\n';
    }
}

void enumerate(Mask a, Mask b, int last, int rows) {
    int cols = size(b);
    if (cols >= rows && rows * cols >= 50) testBase(a, b, rows, cols);
    if (cols <= rows || rows == 8 || cols * 8 < 50) return;
    for (int i = last + 1; i < n; ++i)
        enumerate(a | bit(i), b & ~shift(incidence, i), i, rows + 1);
}

int main() {
    alarm(31);
    enumerate(1, full ^ incidence, 0, 1);
    for (int a = 1; a <= 8; ++a) {
        const auto& c = stats[a];
        std::cout << "a=" << a << " area_candidates=" << c.area << " all_multiplicities_ge_2=" << c.everyPair
                  << " min_pair_gaps=" << (c.everyPair ? c.minGaps : -1)
                  << " degree_exclusions=" << c.degreeExclusion << " other_graph_exclusions=" << c.independentExclusion
                  << " passed_pair_constraints=" << c.candidates << " solutions=" << c.solutions << '\n';
    }
    std::cout << "enumeration complete\n";
}
