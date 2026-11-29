#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>

using Word = std::uint64_t;
using Supports = std::array<unsigned, 15>;
using Components = std::array<unsigned, 16>;

constexpr std::array<Word, 11> tests = {2147418115, 663661903884, 34144976944,
    728266375360, 21653750532, 103293914128, 26322415680, 344922804352,
    414195942664, 581968119809, 1065151898146};
constexpr std::array<std::array<unsigned, 2>, 16> edges = {{{0,9},{0,10},{1,4},{1,8},
    {2,5},{2,10},{3,6},{3,7},{4,8},{4,10},{5,8},{5,9},{6,7},{6,10},{7,9},{8,9}}};
constexpr Word negative = 1099511562240UL;
constexpr Word tagA = 1UL << 40;
constexpr Word tagB = 1UL << 41;
constexpr unsigned positives = 65535;
constexpr unsigned target = positives | (1U << 16);
std::array<Word, 2048> signatures{};
std::array<unsigned, 2048> star{};
std::array<unsigned long, 5> stocks{}, survivors{};
std::array<unsigned long, 5> pairs_remaining{}, possible{};
std::array<std::array<unsigned, 8>, 5> examples{};

struct Dirty {
    Word rejected;
    unsigned lost;
    unsigned common;
    unsigned left;
    unsigned right;
};

void join(Components& parts, unsigned edges) {
    if (__builtin_popcount(edges) < 2) return;
    unsigned component = edges;
    for (unsigned i = 0; i < 16; ++i) {
        if ((edges >> i) & 1) component |= parts[i];
    }
    unsigned affected = component;
    while (affected != 0) {
        const unsigned i = __builtin_ctz(affected);
        parts[i] = component;
        affected &= affected - 1;
    }
}

unsigned parts_touched(const Components& parts, unsigned required) {
    unsigned count = 0;
    while (required != 0) {
        const unsigned i = __builtin_ctz(required);
        required &= ~parts[i];
        ++count;
    }
    return count;
}

bool cover(const std::vector<unsigned>& masks, unsigned required, unsigned budget) {
    if (required == 0) return true;
    if (budget == 0) return false;
    unsigned maximum = 0;
    for (unsigned mask : masks) {
        maximum = std::max(maximum, static_cast<unsigned>(__builtin_popcount(mask & required)));
    }
    if (maximum * budget < static_cast<unsigned>(__builtin_popcount(required))) return false;
    unsigned rare = 0, fewest = masks.size() + 1;
    for (unsigned remaining = required; remaining != 0; remaining &= remaining - 1) {
        const unsigned bit = remaining & -remaining;
        const unsigned count = std::count_if(masks.begin(), masks.end(),
            [bit](unsigned mask) { return (mask & bit) != 0; });
        if (count >= fewest) continue;
        if (count == 0) return false;
        rare = bit;
        fewest = count;
    }
    for (unsigned mask : masks) {
        if ((mask & rare) != 0 && cover(masks, required & ~mask, budget - 1)) return true;
    }
    return false;
}

bool makes_cover(const std::vector<Word>& stock) {
    std::vector<unsigned> masks;
    for (std::size_t i = 0; i < stock.size(); ++i) for (std::size_t j = 0; j <= i; ++j) {
        const Word a = stock[i], b = stock[j];
        if (a & b & negative) continue;
        unsigned out = a & b & positives;
        if (((a | b) & (tagA | tagB)) == (tagA | tagB)) out |= 1U << 16;
        if (out != 0 && std::find(masks.begin(), masks.end(), out) == masks.end()) masks.push_back(out);
    }
    std::vector<unsigned> maximal;
    for (unsigned mask : masks) {
        if (std::none_of(masks.begin(), masks.end(), [mask](unsigned other) {
            return other != mask && (other & mask) == mask;
        })) maximal.push_back(mask);
    }
    return cover(maximal, target, 8);
}

bool exact_cover(const Supports& stock, unsigned added, Dirty a, Dirty b) {
    std::vector<Word> source;
    for (unsigned i = 0; i < 11 + added; ++i) source.push_back(signatures[stock[i]]);
    source.push_back((signatures[a.left] & signatures[a.right]) | tagA);
    source.push_back((signatures[b.left] & signatures[b.right]) | tagB);
    if (makes_cover(source)) return true;
    if (added == 4) return false;
    const std::size_t base_size = source.size();
    for (std::size_t i = base_size - 2; i < base_size; ++i) for (std::size_t j = 0; j < i; ++j) {
        const Word united = source[i] | source[j];
        if (std::find(source.begin(), source.end(), united) != source.end()) continue;
        source.push_back(united);
        if (makes_cover(source)) return true;
        source.pop_back();
    }
    return false;
}

void inspect(const Supports& stock, unsigned added) {
    ++stocks[added];
    Components plain{};
    for (unsigned e = 0; e < 16; ++e) plain[e] = 1U << e;
    for (unsigned i = 11; i < 11 + added; ++i) join(plain, star[stock[i]]);
    const unsigned baseline = parts_touched(plain, positives);
    const unsigned needed = 8 + (4 - added);
    std::array<Dirty, 120> pairs{};
    unsigned count = 0, max_expansion = 0;
    for (unsigned i = 0; i < 11 + added; ++i) for (unsigned j = 0; j <= i; ++j) {
        const unsigned a = stock[i], b = stock[j], both = a & b;
        const Word value = signatures[a] & signatures[b];
        if ((value & negative) == 0) continue;
        const unsigned lost = static_cast<unsigned>(value & ~signatures[both] & positives);
        pairs[count++] = {value & negative, lost, star[both], a, b};
        const unsigned extra = __builtin_popcount(lost)
            + (star[both] == 0 ? 0 : __builtin_popcount(star[both]) - 1);
        max_expansion = std::max(max_expansion, extra);
    }
    if (baseline > needed + 2 * max_expansion) return;
    bool missing = false;
    for (unsigned i = 0; i < count; ++i) for (unsigned j = 0; j < i; ++j) {
        const Dirty a = pairs[i], b = pairs[j];
        if (a.rejected & b.rejected) continue;
        const unsigned lost = a.lost | b.lost;
        const unsigned extra_a = a.common == 0 ? 0 : __builtin_popcount(a.common) - 1;
        const unsigned extra_b = b.common == 0 ? 0 : __builtin_popcount(b.common) - 1;
        if (baseline > needed + __builtin_popcount(lost) + extra_a + extra_b) continue;
        Components projected = plain;
        join(projected, a.common);
        join(projected, b.common);
        if (parts_touched(projected, positives ^ lost) <= needed) {
            if (survivors[added] == 0 && !missing) {
                for (unsigned n = 0; n < added; ++n) examples[added][n] = stock[11+n];
                examples[added][4] = a.left;
                examples[added][5] = a.right;
                examples[added][6] = b.left;
                examples[added][7] = b.right;
            }
            missing = true;
            ++pairs_remaining[added];
            std::cout << "ROW " << added;
            for (unsigned n = 0; n < added; ++n) std::cout << ' ' << stock[11+n];
            std::cout << ' ' << a.left << ' ' << a.right << ' ' << b.left << ' ' << b.right << '\n';
            if (exact_cover(stock, added, a, b)) {
                ++possible[added];
                if (possible[added] == 1) {
                    std::cout << "FOUND candidate supports";
                    for (unsigned n = 0; n < added; ++n) std::cout << ' ' << stock[11+n];
                    std::cout << " dirty " << a.left << ' ' << a.right << ' ' << b.left << ' ' << b.right << '\n';
                }
            }
        }
    }
    if (missing) ++survivors[added];
}

void expand(Supports& stock, unsigned added) {
    inspect(stock, added);
    if (added == 4) return;
    std::array<bool, 2048> seen{};
    const unsigned threshold = added == 0 ? 0 : stock[10 + added];
    for (unsigned i = 0; i < 11 + added; ++i) for (unsigned j = 0; j < i; ++j) {
        const unsigned next = stock[i] | stock[j];
        if (next <= threshold || seen[next] || next == stock[i] || next == stock[j]) continue;
        seen[next] = true;
        stock[11 + added] = next;
        expand(stock, added + 1);
    }
}

int main() {
    std::array<unsigned, 11> neighbors{};
    for (const auto& edge : edges) {
        neighbors[edge[0]] |= 1U << edge[1];
        neighbors[edge[1]] |= 1U << edge[0];
    }
    for (unsigned support = 1; support < 2048; ++support) {
        const unsigned v = __builtin_ctz(support);
        signatures[support] = signatures[support & (support - 1)] | tests[v];
        if (__builtin_popcount(support) < 2) continue;
        for (unsigned center = 0; center < 11; ++center) {
            if (support & ~neighbors[center]) continue;
            for (unsigned e = 0; e < 16; ++e) {
                const auto& edge = edges[e];
                if ((edge[0] == center && ((support >> edge[1]) & 1))
                    || (edge[1] == center && ((support >> edge[0]) & 1))) {
                    star[support] |= 1U << e;
                }
            }
        }
    }
    Supports stock{};
    for (unsigned i = 0; i < 11; ++i) stock[i] = 1U << i;
    expand(stock, 0);
    for (unsigned i = 0; i <= 4; ++i) {
        std::cout << i << " pure ORs " << stocks[i] << " stocks " << survivors[i]
                  << " survivors";
        if (survivors[i] != 0) for (auto e : examples[i]) std::cout << ' ' << e;
        std::cout << " tested pairs " << pairs_remaining[i] << " possible " << possible[i] << '\n';
    }
}
