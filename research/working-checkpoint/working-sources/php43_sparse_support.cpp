#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <random>
#include <vector>

namespace {
constexpr int budget = 28;
constexpr int near_budget = budget + 1;

struct Support {
    std::array<int, near_budget> lines{};
    int size = 0;
    std::uint64_t priority = 0;
};

bool subset(const Support& small, const Support& large) {
    return std::includes(large.lines.begin(), large.lines.begin() + large.size,
                         small.lines.begin(), small.lines.begin() + small.size);
}

bool prefer(const Support& a, const Support& b) {
    if (a.size != b.size) return a.size < b.size;
    return a.priority < b.priority;
}

bool combine(const Support& a, const Support& b, int out, int limit,
             const std::vector<std::uint64_t>& weights, Support& result) {
    int i = 0, j = 0;
    bool inserted = false;
    const auto push = [&](int line) {
        if (result.size == limit) return false;
        result.lines[result.size++] = line;
        result.priority += weights[line];
        return true;
    };
    while (i < a.size || j < b.size) {
        int left = i < a.size ? a.lines[i] : INT32_MAX;
        int right = j < b.size ? b.lines[j] : INT32_MAX;
        int next = std::min(left, right);
        if (next == out) return false;
        if (!inserted && next > out) {
            if (!push(out)) return false;
            inserted = true;
        }
        if (!push(next)) return false;
        if (left == next) ++i;
        if (right == next) ++j;
    }
    return inserted || push(out);
}

bool retain(std::vector<Support>& beam, const Support& candidate, std::size_t cap) {
    if (beam.size() == cap && !prefer(candidate, beam.back())) return false;
    for (const auto& other : beam) {
        if (other.size <= candidate.size && subset(other, candidate)) return false;
    }
    beam.erase(std::remove_if(beam.begin(), beam.end(), [&](const auto& other) {
        return candidate.size < other.size && subset(candidate, other);
    }), beam.end());
    beam.insert(std::lower_bound(beam.begin(), beam.end(), candidate, prefer), candidate);
    if (beam.size() > cap) beam.pop_back();
    return true;
}

void print_support(const Support& support) {
    for (int i = 0; i < support.size; ++i) std::cout << support.lines[i] << ' ';
    std::cout << '\n';
}
}  // namespace

int main(int argc, char** argv) {
    if (argc < 4 || argc > 5) return 2;
    const std::size_t cap = std::stoul(argv[1]);
    const int seconds = std::stoi(argv[2]);
    const int limit = argc == 5 ? near_budget : budget;
    std::mt19937_64 generator(std::stoull(argv[3]));
    int lines, edge_count;
    if (!(std::cin >> lines >> edge_count) || lines < 51 || !cap) return 2;
    std::vector<std::vector<std::pair<int, int>>> incoming(lines);
    for (int i = 0; i < edge_count; ++i) {
        int out, a, b;
        std::cin >> out >> a >> b;
        if (a < 0 || b < 0 || out < 22 || out >= lines || a >= lines || b >= lines) return 2;
        incoming[out].emplace_back(a, b);
    }
    std::vector<std::uint64_t> weights(lines);
    for (auto& weight : weights) weight = generator();
    std::vector<std::vector<Support>> known(lines);
    for (int i = 0; i < 22; ++i) known[i].emplace_back();
    const auto deadline = std::chrono::steady_clock::now() + std::chrono::seconds(seconds);
    bool expired = false;
    for (int round = 0; round < 48; ++round) {
        int changed = 0;
        for (int out = 22; out < lines; ++out) {
            for (auto [a, b] : incoming[out]) {
                if (a == out || b == out) continue;
                for (const auto& left : known[a]) {
                    for (const auto& right : known[b]) {
                        Support combined;
                        if (combine(left, right, out, limit, weights, combined)) {
                            changed += retain(known[out], combined, cap);
                        }
                    }
                }
            }
            if (out == 50 && !known[50].empty() && known[50].front().size <= budget) {
                print_support(known[50].front());
                return 0;
            }
            if (std::chrono::steady_clock::now() >= deadline) {
                expired = true;
                break;
            }
        }
        std::cerr << "round " << round << " insertions " << changed << '\n';
        if (expired || !changed) break;
    }
    for (const auto& support : known[50]) print_support(support);
}
