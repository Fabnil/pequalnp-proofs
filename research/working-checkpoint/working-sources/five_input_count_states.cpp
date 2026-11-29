#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <chrono>
#include <unordered_map>
#include <iostream>
#include <unordered_set>
#include <vector>

namespace {
using Word = uint32_t;
struct State {
    std::array<Word, 11> words{};
    uint8_t size = 0;
    uint8_t remaining = 0;
    bool operator==(const State &b) const {
        return size == b.size && remaining == b.remaining && words == b.words;
    }
};
struct Hash {
    size_t operator()(const State &w) const {
        size_t h = w.remaining * 31 + w.size;
        for (unsigned i = 0; i < w.size; ++i) h = h * 1000003 + w.words[i];
        return h;
    }
};

struct Search {
    Word goal;
    uint64_t allCuts = 0;
    std::unordered_map<Word, uint64_t> cuts;
    std::unordered_set<State, Hash> failed;
    std::vector<std::pair<int, int>> comparisons;
    unsigned nodes = 0;
    std::chrono::steady_clock::time_point deadline;
    bool stopped = false;

    explicit Search(Word target) : goal(norm(target)) {
        std::vector<std::pair<int, int>> ordered;
        for (int a = 0; a < 32; ++a)
            for (int b = a + 1; b < 32; ++b)
                if (((target >> a) ^ (target >> b)) & 1) ordered.emplace_back(a, b);
        auto rank = [target](auto pair) {
            const auto [a,b] = pair;
            const int neg = target >> a & 1 ? b : a;
            const int pos = target >> a & 1 ? a : b;
            bool minimal = true, maximal = true;
            for (int i = 0; i < 5; ++i) {
                if (pos >> i & 1) minimal &= (target >> (pos ^ (1<<i)) & 1) == 0;
                if (!(neg >> i & 1)) maximal &= (target >> (neg ^ (1<<i)) & 1) == 1;
            }
            return std::array<int,3>{__builtin_popcount(a^b)==1 ? 0 : 1,
                minimal && maximal ? 0 : 1, __builtin_popcount(a^b)};
        };
        std::stable_sort(ordered.begin(), ordered.end(), [&](auto a, auto b) { return rank(a)<rank(b); });
        if (ordered.size()>64) ordered.resize(64);
        comparisons = std::move(ordered);
        for (unsigned j = 0; j < comparisons.size(); ++j) allCuts |= uint64_t{1} << j;
        deadline = std::chrono::steady_clock::now() + std::chrono::milliseconds(550);
    }

    uint64_t signature(Word w) {
        auto previous = cuts.find(w);
        if (previous!=cuts.end()) return previous->second;
        uint64_t result = 0;
        for (unsigned j = 0; j < comparisons.size(); ++j) {
            const auto [a,b] = comparisons[j];
            if (((w >> a) ^ (w >> b)) & 1) result |= uint64_t{1} << j;
        }
        cuts.emplace(w,result);
        return result;
    }

    static Word norm(Word x) { return std::min(x, Word(~x)); }

    bool solve(const State &ws) {
        if ((++nodes & 2047)==0 && std::chrono::steady_clock::now()>=deadline) stopped = true;
        if (stopped) return false;
        for (unsigned i = 0; i < ws.size; ++i)
            if (ws.words[i] == goal) return true;
        if (ws.remaining == 0 || ws.size > ws.remaining + 1) return false;
        if (failed.count(ws)) return false;
        for (unsigned i = 0; i < ws.size; ++i) {
            const Word a = ws.words[i];
            for (unsigned j = i + 1; j < ws.size; ++j) {
                const Word b = ws.words[j];
                const std::array<Word,4> values{norm(a & b), norm(a | b), norm(a & ~b), norm(b & ~a)};
                State keep;
                keep.remaining = ws.remaining - 1;
                uint64_t cover = 0;
                for (unsigned t = 0; t < ws.size; ++t) {
                    if (t == i || t == j) continue;
                    keep.words[keep.size++] = ws.words[t];
                    cover |= signature(ws.words[t]);
                }
                for (Word v : values) {
                    if (v == 0 || std::binary_search(ws.words.begin(), ws.words.begin() + ws.size, v)) continue;
                    if (v == goal) return true;
                    for (int coexist = 0; coexist < 4; ++coexist) {
                        State fresh = keep;
                        fresh.words[fresh.size++] = v;
                        uint64_t got = cover | signature(v);
                        if (coexist & 1) { fresh.words[fresh.size++] = a; got |= signature(a); }
                        if (coexist & 2) { fresh.words[fresh.size++] = b; got |= signature(b); }
                        if (fresh.size > fresh.remaining + 1 || got != allCuts) continue;
                        std::sort(fresh.words.begin(), fresh.words.begin() + fresh.size);
                        if (solve(fresh)) return true;
                        if (stopped) return false;
                    }
                }
            }
        }
        failed.insert(ws);
        return false;
    }
};

bool essential(Word w, int i) {
    for (int a = 0; a < 32; ++a)
        if (((w >> a) ^ (w >> (a ^ (1 << i)))) & 1) return true;
    return false;
}
}

int main() {
    uint64_t x;
    while (std::cin >> x) {
        if (x > 4294967295ULL) return 2;
        const Word target = x;
        if (Search::norm(target) == 0) {
            std::cout << x << " 0\n";
            continue;
        }
        Search job(target);
        State root;
        const std::array<Word,5> inputs{0xaaaaaaaa, 0xcccccccc, 0xf0f0f0f0, 0xff00ff00, 0xffff0000};
        for (int i = 0; i < 5; ++i)
            if (essential(target, i)) root.words[root.size++] = Search::norm(inputs[i]);
        std::sort(root.words.begin(), root.words.begin() + root.size);
        for (unsigned k = root.size - 1; k <= 10; ++k) {
            root.remaining = k;
            if (job.solve(root)) {
                std::cout << x << ' ' << k << '\n';
                break;
            }
            if (k == 8) std::cerr << x << " budget=8 nodes=" << job.nodes << " failed=" << job.failed.size() << " stopped=" << job.stopped << "\n";
            if (job.stopped || k == 10) {
                std::cout << x << ' ' << (job.stopped ? k : k+1) << " lower\n";
                break;
            }
        }
    }
}
