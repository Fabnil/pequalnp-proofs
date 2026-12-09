#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <unordered_set>
#include <vector>

using Mask = std::uint32_t;

std::vector<Mask> flats(int dimension) {
    const int points = 1 << dimension;
    std::vector<Mask> linear{1};
    std::unordered_set<Mask> known{1};
    for (std::size_t index = 0; index < linear.size(); ++index) {
        const Mask space = linear[index];
        for (int direction = 1; direction < points; ++direction) {
            if ((space >> direction) & 1U) continue;
            Mask shifted = 0;
            for (int p = 0; p < points; ++p) {
                if ((space >> p) & 1U) shifted |= 1U << (p ^ direction);
            }
            if (known.insert(space | shifted).second) linear.push_back(space | shifted);
        }
    }
    std::unordered_set<Mask> affine{0};
    for (Mask space : linear) for (int anchor = 0; anchor < points; ++anchor) {
        Mask shifted = 0;
        for (int p = 0; p < points; ++p) {
            if ((space >> p) & 1U) shifted |= 1U << (p ^ anchor);
        }
        affine.insert(shifted);
    }
    return {affine.begin(), affine.end()};
}

int main() {
    const auto flats4 = flats(4), flats5 = flats(5);
    std::array<bool, 65536> valid4{};
    std::unordered_set<Mask> valid5;
    for (Mask a : flats4) for (Mask b : flats4) valid4[a | b] = true;
    for (Mask a : flats5) for (Mask b : flats5) valid5.insert(a | b);
    std::vector<Mask> sides;
    for (Mask support = 0; support < valid4.size(); ++support) {
        if (valid4[support]) sides.push_back(support);
    }

    // Parametrize a hyperplane by its three free lower coordinates and its
    // high coordinate. Each signature then stores the bits for one half.
    using Signature = std::array<std::uint8_t, 60>;
    std::vector<Signature> low(sides.size()), high(sides.size());
    int hyperplane = 0;
    for (int normal = 1; normal < 16; ++normal) {
        const int pivot = std::countr_zero(static_cast<unsigned>(normal));
        for (int high_coefficient = 0; high_coefficient < 2; ++high_coefficient) {
            for (int right_side = 0; right_side < 2; ++right_side) {
                for (int free_bits = 0; free_bits < 8; ++free_bits) {
                    const int rest = (free_bits & ((1 << pivot) - 1)) |
                        ((free_bits >> pivot) << (pivot + 1));
                    const int parity = std::popcount(static_cast<unsigned>(rest & normal)) & 1;
                    const int x = rest | ((right_side ^ parity) << pivot);
                    const int y = rest | ((right_side ^ parity ^ high_coefficient) << pivot);
                    for (std::size_t j = 0; j < sides.size(); ++j) {
                        low[j][hyperplane] |= ((sides[j] >> x) & 1U) << free_bits;
                        high[j][hyperplane] |= ((sides[j] >> y) & 1U) << free_bits;
                    }
                }
                ++hyperplane;
            }
        }
    }

    std::uint64_t locally_valid = 0;
    std::uint64_t counterexamples = 0;
    for (std::size_t i = 0; i < sides.size(); ++i) {
        for (std::size_t j = 0; j < sides.size(); ++j) {
            bool okay = true;
            for (int test = 0; test < hyperplane; ++test) {
                const Mask restriction = low[i][test] | (static_cast<Mask>(high[j][test]) << 8);
                if (!valid4[restriction]) {
                    okay = false;
                    break;
                }
            }
            if (!okay) continue;
            ++locally_valid;
            const Mask candidate = sides[i] | (sides[j] << 16);
            if (!valid5.contains(candidate)) {
                if (!counterexamples) {
                    std::cout << "First counterexample:";
                    for (int x = 0; x < 32; ++x) {
                        if ((candidate >> x) & 1U) std::cout << ' ' << x;
                    }
                    std::cout << '\n';
                }
                ++counterexamples;
            }
        }
    }
    std::cout << "valid4=" << sides.size() << " valid5=" << valid5.size()
              << " locally_valid=" << locally_valid << " counterexamples=" << counterexamples << '\n';
    return counterexamples == 0 ? 0 : 1;
}
