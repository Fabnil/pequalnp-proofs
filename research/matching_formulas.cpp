#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <string_view>
#include <vector>

struct Gate {
    char op;
    int left;
    int right;
};

using Bits = std::uint32_t;

constexpr int Inputs = 9;
constexpr Bits Full = (Bits{1} << Inputs) - 1;

class Matching {
public:
    Matching() {
        std::array<int, 3> permutation{0, 1, 2};
        do {
            positive.push_back((Bits{1} << permutation[0]) | (Bits{1} << (3 + permutation[1])) |
                               (Bits{1} << (6 + permutation[2])));
        } while (std::next_permutation(permutation.begin(), permutation.end()));

        for (Bits graph = 0; graph <= Full; ++graph) {
            if (matches(graph)) {
                continue;
            }
            Bits missing = Full ^ graph;
            while (missing && matches(graph | (missing & -missing))) {
                missing &= missing - 1;
            }
            if (!missing) {
                negative.push_back(graph);
            }
        }
    }

    bool matches(Bits graph) const {
        return std::any_of(positive.begin(), positive.end(), [graph](Bits match) {
            return (graph & match) == match;
        });
    }

    std::vector<Bits> positive;
    std::vector<Bits> negative;
};

Bits evaluate(Bits wires, const std::vector<Gate>& gates) {
    int index = Inputs;
    for (const auto& [op, left, right] : gates) {
        const bool a = (wires >> left) & 1;
        const bool b = (wires >> right) & 1;
        const bool value = op == 'a' ? a && b : a || b;
        wires |= Bits(value) << index++;
    }
    return wires;
}

class Separators {
public:
    Separators(const std::vector<Bits>& positive, const std::vector<Bits>& negative)
        : positives(Bits{1} << positive.size()), negatives(Bits{1} << negative.size()),
          common(positives), either(negatives), leaves(positives * negatives) {
        common[0] = std::numeric_limits<Bits>::max();
        for (Bits p = 1; p < positives; ++p) {
            common[p] = common[p & (p - 1)] & positive[__builtin_ctz(p)];
        }
        for (Bits n = 1; n < negatives; ++n) {
            either[n] = either[n & (n - 1)] | negative[__builtin_ctz(n)];
        }
    }

    int solve() {
        for (Bits p = 1; p < positives; ++p) {
            const Bits other_positives = p & (p - 1);
            for (Bits n = 1; n < negatives; ++n) {
                if (common[p] & ~either[n]) {
                    at(p, n) = 1;
                    continue;
                }
                // OR partitions the positive examples. AND partitions the negative examples.
                // Keep the lowest-index example in the first part of each split.
                int best = std::numeric_limits<std::uint8_t>::max();
                for (Bits q = other_positives; q && best > 2; q = (q - 1) & other_positives) {
                    best = std::min(best, at(p ^ q, n) + at(q, n));
                }
                const Bits other_negatives = n & (n - 1);
                for (Bits m = other_negatives; m && best > 2; m = (m - 1) & other_negatives) {
                    best = std::min(best, at(p, n ^ m) + at(p, m));
                }
                at(p, n) = best;
            }
        }
        return at(positives - 1, negatives - 1);
    }

    int witness(std::vector<Gate>& gates, int inputs = Inputs) {
        return emit(positives - 1, negatives - 1, gates, inputs);
    }

    Bits smallest_negative_test_set() {
        const int best = at(positives - 1, negatives - 1);
        Bits answer = negatives - 1;
        for (Bits n = 1; n < negatives; ++n) {
            if (at(positives - 1, n) == best && __builtin_popcount(n) < __builtin_popcount(answer)) {
                answer = n;
            }
        }
        return answer;
    }

private:
    Bits positives;
    Bits negatives;
    std::vector<Bits> common;
    std::vector<Bits> either;
    std::vector<std::uint8_t> leaves;

    std::uint8_t& at(Bits p, Bits n) {
        return leaves[p * negatives + n];
    }

    int emit(Bits p, Bits n, std::vector<Gate>& gates, int inputs) {
        const Bits label = common[p] & ~either[n];
        if (label) {
            return __builtin_ctz(label);
        }
        const int best = at(p, n);
        const Bits ps = p & (p - 1);
        for (Bits q = ps; q; q = (q - 1) & ps) {
            if (at(p ^ q, n) + at(q, n) == best) {
                const int a = emit(p ^ q, n, gates, inputs);
                const int b = emit(q, n, gates, inputs);
                const int wire = inputs + gates.size();
                gates.push_back({'o', a, b});
                return wire;
            }
        }
        const Bits ns = n & (n - 1);
        for (Bits m = ns; m; m = (m - 1) & ns) {
            if (at(p, n ^ m) + at(p, m) == best) {
                const int a = emit(p, n ^ m, gates, inputs);
                const int b = emit(p, m, gates, inputs);
                const int wire = inputs + gates.size();
                gates.push_back({'a', a, b});
                return wire;
            }
        }
        std::abort();
    }
};

int single_shared_signal() {
    const std::vector<Bits> positive{84, 98, 140, 161, 266, 273};
    const std::vector<Bits> negative{79, 121, 151, 186, 295, 316};
    int examined = 0;
    int minimum = std::numeric_limits<int>::max();
    Bits signature;
    int cost;
    while (std::cin >> signature >> cost) {
        if (signature >= (1u << 12) || cost < 0 || cost > 13) {
            return EXIT_FAILURE;
        }
        auto pos = positive;
        auto neg = negative;
        for (std::size_t i = 0; i < pos.size(); ++i) {
            pos[i] |= ((signature >> i) & 1) << Inputs;
            neg[i] |= ((signature >> (i + pos.size())) & 1) << Inputs;
        }
        Separators instance(pos, neg);
        const int size = cost + instance.solve() - 1;
        ++examined;
        minimum = std::min(minimum, size);
        if (size <= 13) {
            std::vector<Gate> gates;
            const int output = instance.witness(gates, Inputs + 1);
            std::cout << "candidate " << signature << ' ' << cost << ' ' << size << ' ' << output;
            for (const auto& [op, a, b] : gates) {
                std::cout << ' ' << op << ' ' << a << ' ' << b;
            }
            std::cout << '\n';
        }
    }
    std::cout << "examined " << examined << " minimum " << minimum << '\n';
    return examined ? EXIT_SUCCESS : EXIT_FAILURE;
}

int main(int argc, char** argv) {
    if (argc == 2 && std::string_view(argv[1]) == "--single-shared") {
        return single_shared_signal();
    }
    if (argc != 1) {
        return EXIT_FAILURE;
    }
    const Matching graph;
    if (graph.positive.size() != 6 || graph.negative.size() != 15) {
        return EXIT_FAILURE;
    }
    int count;
    while (std::cin >> count) {
        if (count < 0 || count > 3) {
            return EXIT_FAILURE;
        }
        std::vector<Gate> gates;
        for (int i = 0; i < count; ++i) {
            Gate g;
            if (!(std::cin >> g.op >> g.left >> g.right) || (g.op != 'a' && g.op != 'o') ||
                g.left < 0 || g.right <= g.left || g.right >= Inputs + i) {
                return EXIT_FAILURE;
            }
            gates.push_back(g);
        }
        auto positive = graph.positive;
        auto negative = graph.negative;
        for (auto& example : positive) {
            example = evaluate(example, gates);
        }
        for (auto& example : negative) {
            example = evaluate(example, gates);
        }
        Separators instance(positive, negative);
        const int size = count + instance.solve() - 1;
        std::cout << count << ' ' << size << '\n';
        if (count == 0) {
            const Bits sample_set = instance.smallest_negative_test_set();
            std::cout << "negative examples";
            for (std::size_t i = 0; i < graph.negative.size(); ++i) {
                if ((sample_set >> i) & 1) {
                    std::cout << ' ' << graph.negative[i];
                }
            }
            std::cout << '\n';
        }
        if (size <= 14) {
            const int output = instance.witness(gates);
            for (Bits graph_bits = 0; graph_bits <= Full; ++graph_bits) {
                if (bool((evaluate(graph_bits, gates) >> output) & 1) != graph.matches(graph_bits)) {
                    return EXIT_FAILURE;
                }
            }
            std::cout << "witness " << output;
            for (const auto& [op, a, b] : gates) {
                std::cout << ' ' << op << ' ' << a << ' ' << b;
            }
            std::cout << '\n';
        }
        std::cout << std::flush;
    }
}
