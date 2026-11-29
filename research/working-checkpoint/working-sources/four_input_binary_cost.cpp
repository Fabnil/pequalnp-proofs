#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <unordered_set>
#include <vector>

namespace {
using Word = uint16_t;
struct State {
    std::array<Word, 8> words{};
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
    std::array<uint64_t, 65536> cuts{};
    std::unordered_set<State, Hash> failed;

    explicit Search(Word target) : goal(norm(target)) {
        std::vector<std::pair<int, int>> cover;
        for (int a = 0; a < 16; ++a)
            for (int b = a + 1; b < 16; ++b)
                if (((target >> a) ^ (target >> b)) & 1) cover.emplace_back(a, b);
        assert(cover.size() <= 64);
        for (unsigned j = 0; j < cover.size(); ++j) allCuts |= uint64_t{1} << j;
        for (unsigned w = 1; w < 32768; ++w) {
            for (unsigned j = 0; j < cover.size(); ++j) {
                const auto [a, b] = cover[j];
                if (((w >> a) ^ (w >> b)) & 1) cuts[w] |= uint64_t{1} << j;
            }
        }
    }

    static Word norm(Word x) { return std::min(x, Word(~x)); }

    bool solve(const State &ws) {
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
                    cover |= cuts[ws.words[t]];
                }
                for (Word v : values) {
                    if (v == 0 || std::binary_search(ws.words.begin(), ws.words.begin() + ws.size, v)) continue;
                    if (v == goal) return true;
                    for (int coexist = 0; coexist < 4; ++coexist) {
                        State fresh = keep;
                        fresh.words[fresh.size++] = v;
                        uint64_t got = cover | cuts[v];
                        if (coexist & 1) { fresh.words[fresh.size++] = a; got |= cuts[a]; }
                        if (coexist & 2) { fresh.words[fresh.size++] = b; got |= cuts[b]; }
                        if (fresh.size > fresh.remaining + 1 || got != allCuts) continue;
                        std::sort(fresh.words.begin(), fresh.words.begin() + fresh.size);
                        if (solve(fresh)) return true;
                    }
                }
            }
        }
        failed.insert(ws);
        return false;
    }
};

bool essential(Word w, int i) {
    for (int a = 0; a < 16; ++a)
        if (((w >> a) ^ (w >> (a ^ (1 << i)))) & 1) return true;
    return false;
}
}

int main() {
    unsigned x;
    while (std::cin >> x) {
        if (x > 65535) return 2;
        const Word target = x;
        if (Search::norm(target) == 0) {
            std::cout << x << " 0\n";
            continue;
        }
        Search job(target);
        State root;
        const std::array<Word,4> inputs{0xaaaa, 0xcccc, 0xf0f0, 0xff00};
        for (int i = 0; i < 4; ++i)
            if (essential(target, i)) root.words[root.size++] = Search::norm(inputs[i]);
        std::sort(root.words.begin(), root.words.begin() + root.size);
        for (unsigned k = root.size - 1; k <= 7; ++k) {
            root.remaining = k;
            if (job.solve(root)) {
                std::cout << x << ' ' << k << '\n';
                break;
            }
            if (k == 7) return 3;
        }
    }
}
