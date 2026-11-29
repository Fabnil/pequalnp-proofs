// Count dead and unit three-matching frames for possible PHP(6,5) clauses.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <vector>

constexpr unsigned pigeons = 6;
constexpr unsigned holes = 5;
constexpr unsigned frames = 1200;
using Profile = std::array<unsigned, frames + 1>;

unsigned edge(unsigned p, unsigned h) { return 1U << (p * holes + h); }

void supersets(std::vector<std::uint16_t>& count, unsigned width) {
    for (unsigned bit = 0; bit < width; ++bit) {
        const unsigned span = 1U << bit;
        for (unsigned base = 0; base < count.size(); base += 2 * span)
            for (unsigned i = base; i < base + span; ++i) count[i] += count[i + span];
    }
}

Profile with_negatives(unsigned n) {
    unsigned negative = 0;
    for (unsigned i = 0; i < n; ++i) negative |= edge(i, i);
    // Positive literals touching a negative literal's row/column can be dropped
    // for this upper bound. This leaves the dead frames fixed and can add units.
    std::vector<unsigned> cells;
    for (unsigned i = n; i < pigeons; ++i)
        for (unsigned j = n; j < holes; ++j) cells.push_back(edge(i, j));
    const unsigned length = 1U << cells.size();
    std::vector<std::uint16_t> dead(length), unitPlusSixDead(length);

    for (unsigned a = 0; a < pigeons; ++a)
        for (unsigned b = a + 1; b < pigeons; ++b)
            for (unsigned c = b + 1; c < pigeons; ++c)
                for (unsigned x = 0; x < holes; ++x)
                    for (unsigned y = 0; y < holes; ++y)
                        for (unsigned z = 0; z < holes; ++z) {
                            if (x == y || y == z || x == z) continue;
                            const unsigned matched = edge(a,x) | edge(b,y) | edge(c,z);
                            unsigned open = 0;
                            for (unsigned p = 0; p < pigeons; ++p)
                                for (unsigned h = 0; h < holes; ++h)
                                    if (p != a && p != b && p != c && h != x && h != y && h != z)
                                        open |= edge(p,h);
                            const unsigned missing = negative & ~matched;
                            if (missing && ((missing & open) != missing || !std::has_single_bit(missing))) continue;
                            unsigned allowed = 0;
                            unsigned openEffective = 0;
                            for (unsigned j = 0; j < cells.size(); ++j) {
                                if (!(cells[j] & (open | matched))) allowed |= 1U << j;
                                if (cells[j] & open) openEffective |= 1U << j;
                            }
                            if (missing) {
                                ++unitPlusSixDead[allowed];
                                continue;
                            }
                            ++dead[allowed];
                            for (unsigned bits = openEffective; bits; bits &= bits - 1)
                                ++unitPlusSixDead[allowed | (bits & -bits)];
                        }
    supersets(dead, static_cast<unsigned>(cells.size()));
    supersets(unitPlusSixDead, static_cast<unsigned>(cells.size()));
    Profile best{};
    for (unsigned p = 0; p < length; ++p) {
        const unsigned d = dead[p];
        const unsigned u = unitPlusSixDead[p] - 6 * d;
        best[d] = std::max(best[d], u);
    }
    return best;
}

struct PurePositive {
    std::array<std::array<unsigned, 6>, 20> parts{};
    std::array<std::array<unsigned, 3>, 10> masks{};
    std::array<std::array<unsigned, 32>, 10> freeWeight{}, complement{};
    std::array<unsigned, 512> matchings{};
    std::array<unsigned, pigeons> row{};
    Profile best{};
    unsigned matrices = 0;

    PurePositive() {
        unsigned t = 0;
        for (unsigned a = 0; a < pigeons; ++a)
            for (unsigned b = a+1; b < pigeons; ++b)
                for (unsigned c = b+1; c < pigeons; ++c) {
                    unsigned r = 3;
                    parts[t][0] = a; parts[t][1] = b; parts[t][2] = c;
                    for (unsigned q = 0; q < pigeons; ++q)
                        if (q != a && q != b && q != c) parts[t][r++] = q;
                    ++t;
                }
        t = 0;
        for (unsigned a = 0; a < holes; ++a)
            for (unsigned b = a+1; b < holes; ++b) {
                unsigned r = 0;
                for (unsigned q = 0; q < holes; ++q)
                    if (q != a && q != b) masks[t][r++] = q;
                for (unsigned v = 0; v < 32; ++v) {
                    freeWeight[t][v] = std::popcount(v & ((1U<<a) | (1U<<b)));
                    for (unsigned j = 0; j < 3; ++j) complement[t][v] |= (v >> masks[t][j] & 1) << j;
                }
                ++t;
            }
        for (unsigned m = 0; m < matchings.size(); ++m) {
            std::array<unsigned,3> perm{0,1,2};
            do {
                const unsigned needed = (1U << perm[0]) | (8U << perm[1]) | (64U << perm[2]);
                matchings[m] += (m & needed) == 0;
            } while (std::next_permutation(perm.begin(), perm.end()));
        }
    }

    void visit(unsigned pos, unsigned floor) {
        if (pos != row.size()) {
            for (unsigned i = floor; i < 32; ++i) {
                row[pos] = i;
                visit(pos + 1, i);
            }
            return;
        }
        ++matrices;
        unsigned d = 0, u = 0;
        for (unsigned c = 0; c < 10; ++c) {
            std::array<unsigned,6> w{}, m{};
            for (unsigned i = 0; i < row.size(); ++i) {
                w[i] = freeWeight[c][row[i]];
                m[i] = complement[c][row[i]];
            }
            for (const auto& t : parts) {
                unsigned k = w[t[0]] + w[t[1]] + w[t[2]];
                if (k > 1) continue;
                unsigned n = matchings[m[t[3]] | (m[t[4]] << 3) | (m[t[5]] << 6)];
                if (k == 0) d += n;
                else u += n;
            }
        }
        best[d] = std::max(best[d],u);
    }
};

void report(const Profile& profile) {
    unsigned current = 0;
    for (unsigned d = 0; d < profile.size(); ++d) {
        if (d == 0 || profile[d] > current) {
            current = profile[d];
            std::cout << '(' << d << ',' << current << ") ";
        }
    }
    std::cout << '\n';
}

int main() {
    PurePositive positives;
    positives.visit(0,0);
    std::cout << "0 negatives (" << positives.matrices << " sorted row patterns) ";
    report(positives.best);
    Profile all = positives.best;
    for (unsigned n = 1; n <= 4; ++n) {
        auto profile = with_negatives(n);
        std::cout << n << " negatives ";
        report(profile);
        for (unsigned i = 0; i < all.size(); ++i) all[i] = std::max(all[i],profile[i]);
    }
    std::cout << "max cases ";
    report(all);
    unsigned bound = 0;
    for (unsigned n = 1; n <= 19 && bound < frames; ++n) {
        unsigned gain = *std::max_element(all.begin(), all.begin() + bound + 1);
        bound = std::min(frames, bound + gain);
        std::cout << n << ' ' << gain << ' ' << bound << '\n';
    }
}
