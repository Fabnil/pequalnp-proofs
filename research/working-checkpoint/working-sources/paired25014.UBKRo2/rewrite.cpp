#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <random>
#include <string>
#include <unordered_set>
#include <vector>

constexpr int inputs = 8;
constexpr int maximum = 24;
constexpr std::uint64_t table = 14500150567228511850ULL;
constexpr std::array<int, inputs> pi{2, 3, 5, 6, 1, 0, 4, 7};
constexpr std::uint64_t universe = (1ULL << 36) - 1;

struct Gate {
    unsigned a, b;
    bool either;
};

using Values = std::array<std::uint64_t, maximum>;
using Circuit = std::vector<Gate>;

Values roots;
std::uint64_t target;

std::uint64_t apply(bool either, std::uint64_t a, std::uint64_t b) {
    return either ? a | b : a & b;
}

void setup() {
    int row = inputs;
    for (int i = 0; i < inputs; ++i) {
        roots[i] |= 1ULL << i;
        for (int j = i + 1; j < inputs; ++j, ++row) {
            roots[i] |= 1ULL << row;
            roots[j] |= 1ULL << row;
            if (table >> (8 * i + pi[j]) & 1U) {
                target |= 1ULL << row;
            }
        }
    }
    assert(row == 36);
}

Values evaluate(const Circuit &gates, int invert = -1) {
    Values out = roots;
    int wire = inputs;
    for (const auto &g : gates) {
        out[wire] = apply(g.either, out[g.a], out[g.b]);
        if (wire == invert) {
            out[wire] ^= universe;
        }
        ++wire;
    }
    return out;
}

std::array<std::uint32_t, maximum> dependencies(const Circuit &gates) {
    std::array<std::uint32_t, maximum> out{};
    int wire = inputs;
    for (const auto &g : gates) {
        out[wire++] = out[g.a] | out[g.b] | (1U << g.a) | (1U << g.b);
    }
    return out;
}

std::string signature(const Circuit &circuit) {
    std::string out;
    out.reserve(circuit.size() * 2);
    for (const auto &g : circuit) {
        out += static_cast<char>(2 * g.a + g.either);
        out += static_cast<char>(g.b);
    }
    return out;
}

struct Builder {
    const Circuit &old;
    unsigned replaced;
    Circuit replacement;
    std::array<int, maximum + 2> renamed;
    Values values;
    Circuit result;

    Builder(const Circuit &initial, unsigned wire, Circuit new_gates)
        : old(initial), replaced(wire), replacement(std::move(new_gates)), values(roots) {
        renamed.fill(-1);
        for (int i = 0; i < inputs; ++i) {
            renamed[i] = i;
        }
    }

    unsigned insert(const Gate &g) {
        const auto left = visit(g.a), right = visit(g.b);
        const auto value = apply(g.either, values[left], values[right]);
        const unsigned wire = inputs + result.size();
        for (unsigned i = 0; i < wire; ++i) {
            if (values[i] == value) {
                return i;
            }
        }
        result.push_back({std::min(left, right), std::max(left, right), g.either});
        assert(wire < values.size());
        values[wire] = value;
        return wire;
    }

    unsigned visit(unsigned wire) {
        if (renamed[wire] >= 0) {
            return renamed[wire];
        }
        if (wire == replaced) {
            if (replacement.size() == 1 && replacement.front().a == replacement.front().b) {
                return renamed[wire] = visit(replacement.front().a);
            }
            return renamed[wire] = insert(replacement.back());
        }
        if (wire >= maximum) {
            return renamed[wire] = insert(replacement[wire - maximum]);
        }
        return renamed[wire] = insert(old[wire - inputs]);
    }

    bool finish() {
        const unsigned out = visit(inputs + old.size() - 1);
        // Semantic dedup can turn the output into a previously emitted wire.
        // Retain only its cone in that case and drop any other new dead gates.
        const auto cone = dependencies(result);
        Circuit trimmed;
        std::array<unsigned, maximum> mapping{};
        for (int i = 0; i < inputs; ++i) {
            mapping[i] = i;
        }
        const auto keep = cone[out] | (1U << out);
        for (unsigned wire = inputs; wire < inputs + result.size(); ++wire) {
            if (keep >> wire & 1U) {
                const auto g = result[wire - inputs];
                mapping[wire] = inputs + trimmed.size();
                trimmed.push_back({mapping[g.a], mapping[g.b], g.either});
            }
        }
        result = std::move(trimmed);
        return values[out] == target;
    }
};

void print(const Circuit &gates) {
    std::cout << "witness " << gates.size() << '\n';
    for (const auto &g : gates) {
        std::cout << (g.either ? "or " : "and ") << g.a << ' ' << g.b << '\n';
    }
}

int main(int argc, char **argv) {
    setup();
    const Circuit original{
        {2, 7, true}, {8, 5, true}, {0, 9, true}, {0, 6, true},
        {2, 4, true}, {1, 12, true}, {4, 8, true}, {4, 7, true},
        {3, 10, false}, {11, 13, false}, {5, 14, false}, {1, 15, false},
        {16, 17, true}, {20, 18, true}, {21, 19, true}
    };
    assert(evaluate(original)[inputs + original.size() - 1] == target);
    std::mt19937 rng(42425014);
    std::unordered_set<std::string> seen{signature(original)};
    std::vector<Circuit> queue{original};
    std::uint64_t rewrites = 0;
    unsigned checked = 0, double_checks = 0;
    const auto deadline = std::chrono::steady_clock::now()
        + std::chrono::seconds(argc > 1 ? std::atoi(argv[1]) : 12);
    const bool doubles = argc > 2;
    while (!queue.empty() && std::chrono::steady_clock::now() < deadline) {
        const auto chosen = rng() % queue.size();
        Circuit gates = std::move(queue[chosen]);
        queue[chosen] = std::move(queue.back());
        queue.pop_back();
        const auto values = evaluate(gates);
        const auto deps = dependencies(gates);
        const auto output = inputs + gates.size() - 1;
        ++checked;

        auto try_replacement = [&](unsigned wire, Circuit replacement) {
            ++rewrites;
            Builder builder(gates, wire, std::move(replacement));
            assert(builder.finish());
            if (builder.result.size() < original.size()) {
                assert(evaluate(builder.result)[inputs + builder.result.size() - 1] == target);
                print(builder.result);
                return true;
            }
            if (builder.result.size() == original.size()
                && seen.insert(signature(builder.result)).second) {
                queue.push_back(std::move(builder.result));
            }
            return false;
        };

        const bool consider_double = doubles && (checked <= 64 || checked % 13 == 0);
        if (consider_double) {
            ++double_checks;
        }
        for (unsigned w = inputs; w <= output; ++w) {
            const auto care = values[output] ^ evaluate(gates, static_cast<int>(w))[output];
            const auto need = values[w] & care;
            std::vector<unsigned> independent;
            for (unsigned a = 0; a <= output; ++a) {
                if (a != w && (deps[a] >> w & 1U) == 0) {
                    independent.push_back(a);
                    if ((values[a] & care) == need && try_replacement(w, {{a, a, true}})) {
                        return 0;
                    }
                }
            }
            for (auto a : independent) {
                for (auto b : independent) {
                    if (b <= a) {
                        continue;
                    }
                    for (const bool op : {false, true}) {
                        const auto partial = apply(op, values[a], values[b]);
                        if ((partial & care) == need && try_replacement(w, {{a, b, op}})) {
                            return 0;
                        }
                        if (!consider_double) {
                            continue;
                        }
                        for (auto c : independent) {
                            for (const bool outer : {false, true}) {
                                if ((apply(outer, partial, values[c]) & care) == need &&
                                    try_replacement(w, {{a, b, op}, {maximum, c, outer}})) {
                                    return 0;
                                }
                            }
                        }
                    }
                }
            }
        }
        if (queue.size() > 4000) {
            std::shuffle(queue.begin(), queue.end(), rng);
            queue.resize(2500);
        }
    }
    std::cout << "states " << checked << ", two-gate states " << double_checks
              << ", feasible rewrites " << rewrites << ", discovered "
              << seen.size() << ", frontier " << queue.size() << '\n';
}
