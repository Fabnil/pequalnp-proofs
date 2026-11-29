#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <set>
#include <unordered_set>
#include <vector>

using Mask = std::uint64_t;
static constexpr Mask positive = 65535;
static constexpr Mask negative = 1099511562240;
static constexpr std::array<Mask, 11> raw {
    2147418115, 663661903884, 34144976944, 728266375360, 21653750532,
    103293914128, 26322415680, 344922804352, 414195942664,
    581968119809, 1065151898146
};

static constexpr int maxBudget = 4;
using Extra = std::array<Mask, maxBudget>;

struct ExtraHash {
    std::size_t operator()(const Extra &masks) const {
        std::size_t hash = 0;
        for (Mask mask : masks) {
            hash = (hash ^ (mask * 0x9e3779b97f4a7c15ULL)) * 0x100000001b3ULL;
        }
        return hash;
    }
};

class Experiment {
    int budget;
    std::array<Mask, raw.size() + maxBudget> wires{};
    std::array<std::pair<int, int>, maxBudget> gates{};
    std::array<std::unordered_set<Extra, ExtraHash>, maxBudget + 1> seen{};
    std::array<std::size_t, maxBudget + 1> bad{};
    std::array<std::size_t, maxBudget + 1> productive{};
    std::array<std::set<Mask>, maxBudget + 1> productiveEdges{};

    void check(int depth, int a, int b, int c, int d) {
        Mask x = wires[a];
        Mask y = wires[b];
        Mask z = wires[c];
        Mask t = wires[d];
        const Mask common = x & y & z & t;
        if (common & negative) return;
        const Mask ab = x & y & negative;
        if (!(ab & z) || !(ab & t)) return;
        const Mask cd = z & t & negative;
        if (!(cd & x) || !(cd & y)) return;
        ++bad[depth];
        if (common & positive) {
            ++productive[depth];
            productiveEdges[depth].insert(common);
        }
        if ((common == 0 && (depth != 2 || bad[depth] > 2)) ||
            (common != 0 && productive[depth] > 5)) return;
        std::cout << "example depth=" << depth << " gates";
        for (int i = 0; i < depth; ++i) {
            std::cout << " (" << gates[i].first << "," << gates[i].second << ")";
        }
        std::cout << " wire-indices " << a << ' ' << b << ' ' << c << ' ' << d
                  << " masks " << x << ' ' << y << ' ' << z << ' ' << t
                  << " dirty " << (x & y) << ' ' << (z & t)
                  << " positive-common " << common
                  << " cross-negatives " << (ab & z) << ' ' << (ab & t)
                  << ' ' << (cd & x) << ' ' << (cd & y) << '\n';
    }

    void checkNew(int depth, int d) {
        for (int a = 0; a < d; ++a)
            for (int b = a + 1; b < d; ++b)
                for (int c = b + 1; c < d; ++c)
                    check(depth, a, b, c, d);
    }

    void walk(int depth) {
        if (depth == budget) return;
        const int next = int(raw.size()) + depth;
        for (int a = 0; a < next; ++a) {
            for (int b = a + 1; b < next; ++b) {
                Mask v = wires[a] | wires[b];
                auto end = wires.begin() + next;
                if (std::find(wires.begin(), end, v) != end) continue;
                wires[next] = v;
                Extra key{};
                std::copy_n(wires.begin() + raw.size(), depth + 1, key.begin());
                std::sort(key.begin(), key.begin() + depth + 1);
                if (!seen[depth + 1].insert(key).second) continue;
                gates[depth] = {a, b};
                checkNew(depth + 1, next);
                walk(depth + 1);
            }
        }
    }

  public:
    explicit Experiment(int maxOr) : budget(maxOr) {
        std::copy(raw.begin(), raw.end(), wires.begin());
    }

    void run() {
        for (int d = 3; d < int(raw.size()); ++d) checkNew(0, d);
        walk(0);
        for (int depth = 0; depth <= budget; ++depth) {
            std::cout << "depth=" << depth
                      << " unique-stocks=" << (depth == 0 ? 1 : seen[depth].size())
                      << " new-counterexamples=" << bad[depth]
                      << " new-with-positive=" << productive[depth] << '\n';
            if (!productiveEdges[depth].empty()) {
                std::cout << "productive-intersections";
                for (Mask intersection : productiveEdges[depth]) std::cout << ' ' << intersection;
                std::cout << '\n';
            }
        }
    }
};

int main(int argc, char **argv) {
    int budget = argc == 2 ? std::atoi(argv[1]) : 3;
    if (budget < 0 || budget > maxBudget) return 2;
    std::set<Mask> signatures;
    std::set<Mask> negativeSignatures;
    std::array<Mask, 1 << raw.size()> closures{};
    for (unsigned set = 1; set < closures.size(); ++set) {
        unsigned first = set & -set;
        int index = __builtin_ctz(first);
        closures[set] = closures[set ^ first] | raw[index];
        signatures.insert(closures[set]);
        negativeSignatures.insert(closures[set] & negative);
    }
    std::cout << "OR signatures=" << signatures.size()
              << " negative signatures=" << negativeSignatures.size() << '\n';
    Experiment(budget).run();
}
