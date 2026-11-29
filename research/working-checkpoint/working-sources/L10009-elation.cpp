#define main unconstrained_main
#include "L10009-swap.cpp"
#undef main

using Quotient = std::array<uint64_t, 5>;

struct Orbit {
    std::array<std::pair<uint32_t, uint32_t>, 5> masks;
    Quotient classes{};
    int size;
};

uint32_t permute(uint32_t mask, const std::array<int, 31>& action) {
    uint32_t result = 0;
    while (mask) {
        const int position = __builtin_ctz(mask);
        mask &= mask - 1;
        result |= uint32_t(1) << action[position];
    }
    return result;
}

int quotient_count(const Quotient& bits) {
    int count = 0;
    for (uint64_t word : bits) count += __builtin_popcountll(word);
    return count;
}

template <typename F>
void quotient_cells(const Quotient& bits, F visit) {
    for (int word = 0; word < int(bits.size()); ++word) {
        uint64_t remaining = bits[word];
        while (remaining) {
            const int cell = word * 64 + __builtin_ctzll(remaining);
            remaining &= remaining - 1;
            visit(cell);
        }
    }
}

int main(int argc, char** argv) try {
    if (argc != 6) return 2;
    constexpr int fixedSlots = 4;
    constexpr int order = 5;
    constexpr int slots = 7;
    std::ifstream input(argv[1]);
    const Instance matrix(input);
    std::ifstream action(argv[5]);
    int actionOrder;
    std::array<int, 31> pointAction, columnAction;
    action >> actionOrder;
    for (auto& i : pointAction) action >> i;
    for (auto& i : columnAction) action >> i;
    if (!action || actionOrder != order) return 2;
    for (int i = 0; i < 31; ++i)
        if (permute(matrix.zeros[i], columnAction) != matrix.zeros[pointAction[i]]) return 2;
    std::array<int, 31 * 31> classes;
    classes.fill(-1);
    int classCount = 0;
    for (int row = 0; row < 31; ++row) {
        for (int col = 0; col < 31; ++col) {
            if ((matrix.zeros[row] & (uint32_t(1) << col)) == 0 || classes[31 * row + col] != -1) continue;
            int i = row, j = col;
            for (int t = 0; t < order; ++t) {
                classes[31 * i + j] = classCount;
                i = pointAction[i];
                j = columnAction[j];
            }
            ++classCount;
        }
    }
    if (classCount > 320) return 2;
    std::vector<Orbit> orbits;
    std::array<std::vector<int>, 2> bySize;
    std::array<std::array<std::vector<int>, 320>, 2> byCell;
    std::vector<Rectangle> rectangles = matrix.boxes;
    std::unordered_set<uint32_t> invariant{0};
    for (int j = 0; j < 31; ++j) {
        uint32_t cycle = 0;
        for (int k = j, t = 0; t < order; ++t, k = columnAction[k])
            cycle |= uint32_t(1) << k;
        std::vector<uint32_t> previous(invariant.begin(), invariant.end());
        for (uint32_t set : previous) invariant.insert(set | cycle);
    }
    for (uint32_t b : invariant) {
        if (!b || matrix.index.count(b)) continue;
        Rectangle fixed{0, b, {}};
        uint32_t closure = (uint32_t(1) << 31) - 1;
        for (int i = 0; i < 31; ++i) {
            if ((matrix.zeros[i] & b) != b) continue;
            fixed.rows |= uint32_t(1) << i;
            closure &= matrix.zeros[i];
            for (uint32_t values = b; values; values &= values - 1)
                add(fixed.cells, 31 * i + __builtin_ctz(values));
        }
        if (fixed.rows != 0 && closure == b) rectangles.push_back(fixed);
    }
    for (const Rectangle& rectangle : rectangles) {
        const uint32_t col1 = permute(rectangle.cols, columnAction);
        Orbit orbit;
        orbit.size = rectangle.cols == col1 ? 1 : order;
        uint32_t row = rectangle.rows, col = rectangle.cols;
        bool representative = true;
        for (int t = 0; t < orbit.size; ++t) {
            orbit.masks[t] = {row, col};
            representative &= col >= rectangle.cols;
            row = permute(row, pointAction);
            col = permute(col, columnAction);
        }
        if (!representative) continue;
        cells(rectangle.cells, matrix.length, [&](int c) {
            const int id = classes[c];
            if (id < 0) throw std::runtime_error("Nonzero cell in quotient");
            orbit.classes[id / 64] |= uint64_t(1) << (id % 64);
        });
        const int kind = orbit.size == 1 ? 0 : 1;
        if (kind == 1 && quotient_count(orbit.classes) < 37) continue;
        const int index = int(orbits.size());
        orbits.push_back(orbit);
        bySize[kind].push_back(index);
        quotient_cells(orbit.classes, [&](int c) { byCell[kind][c].push_back(index); });
    }
    std::cout << "Classes " << classCount << ", fixed " << bySize[0].size()
              << ", triples " << bySize[1].size() << std::endl;
    if (bySize[0].size() < size_t(fixedSlots) || bySize[1].size() < size_t(slots - fixedSlots)) return 2;
    std::mt19937 random(std::stoul(argv[4]));
    auto sample = [&](const auto& options) { return options[random() % options.size()]; };
    auto ending = Clock::now() + std::chrono::seconds(std::stoi(argv[3]));
    int best = classCount + 1;
    std::vector<int> elite(slots), chosen(slots);
    std::vector<int> avoid(orbits.size());
    int step = 1;
    while (Clock::now() < ending) {
        std::array<int, 320> frequency{}, heat{};
        std::fill(avoid.begin(), avoid.end(), 0);
        for (int position = 0; position < slots; ++position) {
            const int kind = position < fixedSlots ? 0 : 1;
            int index = sample(bySize[kind]);
            if (best < classCount && random() % 4) index = elite[position];
            chosen[position] = index;
            quotient_cells(orbits[index].classes, [&](int c) { ++frequency[c]; });
        }
        const int restart = step + 3500;
        for (; step < restart && ((step % 256 != 0) || Clock::now() < ending); ++step) {
            std::vector<int> missing;
            for (int c = 0; c < classCount; ++c) if (!frequency[c]) missing.push_back(c);
            if (int(missing.size()) < best) {
                best = int(missing.size());
                elite = chosen;
                std::cout << best << " quotient classes missing at " << step << std::endl;
                std::ofstream near(argv[2] + std::string(".near"));
                for (int index : elite) {
                    const Orbit& orbit = orbits[index];
                    for (int t = 0; t < orbit.size; ++t) {
                        near << orbit.masks[t].first << ' ' << orbit.masks[t].second << '\n';
                    }
                }
            }
            if (missing.empty()) {
                std::ofstream output(argv[2]);
                output << '[';
                bool comma = false;
                for (int index : chosen) {
                    const Orbit& orbit = orbits[index];
                    for (int i = 0; i < orbit.size; ++i) {
                        if (comma) output << ", ";
                        comma = true;
                        output << '[' << orbit.masks[i].first << ", " << orbit.masks[i].second << ']';
                    }
                }
                output << "]\n";
                return output ? 0 : 1;
            }
            if (step % 11 == 0) for (int c : missing) heat[c] = std::min(heat[c] + 1, 8);
            if (step % 173 == 0)
                for (int c = 0; c < classCount; ++c) if (heat[c] && random() % 4 == 0) --heat[c];
            const int anchor = sample(missing);
            int fullScore = -100000, replacement = -1, slot = -1;
            std::vector<Quotient> needed(slots);
            Quotient uncovered{}, heavy{};
            for (int c : missing) uncovered[c / 64] |= uint64_t(1) << (c % 64);
            for (int c = 0; c < classCount; ++c)
                if (heat[c] >= 3) heavy[c / 64] |= uint64_t(1) << (c % 64);
            std::vector<int> losses(slots);
            for (int p = 0; p < slots; ++p) {
                needed[p] = uncovered;
                quotient_cells(orbits[chosen[p]].classes, [&](int c) {
                    if (frequency[c] == 1) {
                        losses[p] += 3 + (heat[c] >= 3 ? 2 : 0);
                        needed[p][c / 64] |= uint64_t(1) << (c % 64);
                    }
                });
            }
            for (int p = 0; p < slots; ++p) {
                const auto& options = byCell[p >= fixedSlots][anchor];
                if (options.empty()) continue;
                const int tested = std::min(int(options.size()), p < fixedSlots ? 350 : 285);
                int offset = int(random() % options.size());
                for (int i = 0; i < tested; ++i) {
                    const int index = options[(offset + i) % options.size()];
                    if (avoid[index] > step || std::find(chosen.begin(), chosen.end(), index) != chosen.end()) continue;
                    int score = -losses[p];
                    for (int word = 0; word < int(needed[p].size()); ++word) {
                        const uint64_t adds = needed[p][word] & orbits[index].classes[word];
                        score += 3 * __builtin_popcountll(adds) + 2 * __builtin_popcountll(adds & heavy[word]);
                    }
                    if (score > fullScore) {
                        fullScore = score;
                        replacement = index;
                        slot = p;
                    }
                }
            }
            if (replacement < 0) continue;
            const int old = chosen[slot];
            avoid[old] = step + 10 + random() % 30;
            quotient_cells(orbits[old].classes, [&](int c) { --frequency[c]; });
            chosen[slot] = replacement;
            quotient_cells(orbits[replacement].classes, [&](int c) { ++frequency[c]; });
        }
    }
    return 1;
} catch (const std::exception& error) {
    std::cerr << error.what() << '\n';
    return 1;
}
