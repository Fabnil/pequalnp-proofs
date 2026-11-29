#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <vector>

struct Gate {
    bool is_or;
    unsigned left;
    unsigned right;
};

int main() {
    constexpr std::array<uint32_t, 5> inputs{
        0xaaaaaaaa, 0xcccccccc, 0xf0f0f0f0, 0xff00ff00, 0xffff0000
    };
    unsigned key, count, output, target_count;
    bool force;
    while (std::cin >> key >> count >> output >> force >> target_count) {
        if (count > 24 || output >= count + inputs.size()) return 2;
        std::vector<Gate> gates(count);
        std::vector<uint64_t> uses(count + inputs.size(), 0);
        for (unsigned i = 0; i < count; ++i) {
            auto& g = gates[i];
            std::cin >> g.is_or >> g.left >> g.right;
            if (g.left >= inputs.size() + i || g.right >= inputs.size() + i) return 2;
            uses[g.left] |= uint64_t{1} << (2 * i);
            uses[g.right] |= uint64_t{1} << (2 * i + 1);
        }
        uses[output] |= uint64_t{1} << (2 * count);
        std::unordered_map<uint32_t, unsigned> targets;
        for (unsigned i = 0; i < target_count; ++i) {
            uint32_t t;
            std::cin >> t;
            targets[t] = i;
        }
        const uint32_t fixed = force ? ~uint32_t{0} : 0;
        auto test = [&](uint64_t one, uint64_t two) {
            if (targets.empty()) return;
            const uint64_t combined = one | two;
            std::array<uint32_t, 29> wires{};
            std::copy(inputs.begin(), inputs.end(), wires.begin());
            for (unsigned i = 0; i < count; ++i) {
                const auto& g = gates[i];
                const auto a = (combined >> (2 * i)) & 1 ? fixed : wires[g.left];
                const auto b = (combined >> (2 * i + 1)) & 1 ? fixed : wires[g.right];
                wires[inputs.size() + i] = g.is_or ? a | b : a & b;
            }
            const auto result = (combined >> (2 * count)) & 1 ? fixed : wires[output];
            if (auto hit = targets.find(result); hit != targets.end()) {
                std::cout << key << ' ' << result << ' ' << one << ' ' << two << '\n';
                targets.erase(hit);
            }
        };
        for (unsigned i = 0; i < uses.size() && !targets.empty(); ++i) {
            for (uint64_t a = uses[i]; a; a = (a - 1) & uses[i]) {
                test(a, 0);
                for (unsigned j = i + 1; j < uses.size(); ++j) {
                    for (uint64_t b = uses[j]; b; b = (b - 1) & uses[j]) test(a, b);
                }
            }
        }
    }
}
