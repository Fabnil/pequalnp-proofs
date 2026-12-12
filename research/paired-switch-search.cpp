#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>

using Word = std::uint32_t;
constexpr int bits = 27;
constexpr Word all = (1u << bits) - 1;

std::array<std::array<int, bits>, bits> add;
std::array<std::array<std::array<Word, 512>, 3>, bits> translation;
std::array<int, 8> columns;
std::array<int, 3> pivots;
int best_size = 0;
int best_dimension = 0;
bool projection_obstruction = false;
int rank_target = 3;
std::uint64_t systems = 0;
std::uint64_t fibres = 0;

void setup() {
    for (int x = 0; x < bits; ++x)
        for (int y = 0; y < bits; ++y)
            add[x][y] = (x + y) % 3 + 3 * ((x / 3 + y / 3) % 3)
                      + 9 * ((x / 9 + y / 9) % 3);
    for (int x = 0; x < bits; ++x)
        for (int block = 0; block < 3; ++block)
            for (int mask = 1; mask < 512; ++mask)
                translation[x][block][mask] =
                    translation[x][block][mask & (mask - 1)]
                    | (1u << add[x][9 * block + std::countr_zero((unsigned)mask)]);
}

Word translate(int by, Word set) {
    return translation[by][0][set & 511] | translation[by][1][(set >> 9) & 511]
           | translation[by][2][set >> 18];
}

Word expand(Word set, int a, int b) {
    set |= translate(a, set);
    return set | translate(b, set);
}

void count_fibres() {
    ++systems;
    Word bad = 0;
    for (int k = 0; k < 4; ++k) {
        Word set = 1u << add[columns[2 * k]][columns[2 * k + 1]];
        for (int j = 0; j < 4; ++j)
            if (j != k) set = expand(set, columns[2 * j], columns[2 * j + 1]);
        bad |= set;
        if (bad == all) return;
    }
    int counts[bits] = {};
    int left[9];
    int right[9];
    auto populate_pair = [](int* out, int begin) {
        int a[] = {0, columns[begin], columns[begin + 1]};
        int b[] = {0, columns[begin + 2], columns[begin + 3]};
        for (int x : a)
            for (int y : b)
                *out++ = add[x][y];
    };
    populate_pair(left, 0);
    populate_pair(right, 4);
    for (int x : left)
        for (int y : right)
            ++counts[add[x][y]];
    for (int t = 0; t < bits; ++t) {
        if ((bad >> t) & 1) continue;
        if (counts[t] == 0) continue;
        ++fibres;
        if (counts[t] > best_size) {
            best_size = counts[t];
            std::printf("max %d in fibre %d; columns", best_size, t);
            for (auto a : columns) std::printf(" %d", a);
            std::puts("");
            std::fflush(stdout);
        }
        if (counts[t] <= best_dimension + 1 && projection_obstruction) continue;
        int base[8] = {};
        bool started = false;
        int basis[8][8] = {};
        int dimension = 0;
        int local_points[81][4] = {};
        int point_count = 0;
        for (int k = 0; k < 9; ++k)
            for (int l = 0; l < 9; ++l) {
                if (add[left[k]][right[l]] != t) continue;
                int local[4] = {k / 3, k % 3, l / 3, l % 3};
                std::copy(local, local + 4, local_points[point_count++]);
                int point[8] = {};
                for (int j = 0; j < 4; ++j)
                    if (local[j]) point[2 * j + local[j] - 1] = 1;
                if (!started) {
                    std::copy(point, point + 8, base);
                    started = true;
                    continue;
                }
                for (int j = 0; j < 8; ++j)
                    point[j] = (point[j] + 3 - base[j]) % 3;
                for (int j = 0; j < 8; ++j) {
                    if (point[j] == 0) continue;
                    if (basis[j][j] != 0) {
                        const int pivot = point[j];
                        for (int i = j; i < 8; ++i)
                            point[i] = (point[i] + 6 - pivot * basis[j][i]) % 3;
                    } else {
                        const int pivot = point[j];
                        for (int i = j; i < 8; ++i)
                            basis[j][i] = pivot * point[i] % 3;
                        ++dimension;
                        break;
                    }
                }
            }
        if (dimension > best_dimension) {
            best_dimension = dimension;
            std::printf("max dimension %d, volume %d in fibre %d; columns", dimension, counts[t], t);
            for (auto a : columns) std::printf(" %d", a);
            std::puts("");
            std::fflush(stdout);
        }
        if (projection_obstruction) continue;
        bool found_projection = false;
        for (int choose = 0; choose < 16; ++choose) {
            unsigned images = 0;
            for (int k = 0; k < point_count; ++k) {
                int image = 0;
                for (int j = 0; j < 4; ++j)
                    if (local_points[k][j] == 1 + ((choose >> j) & 1)) image |= 1 << j;
                images |= 1u << image;
            }
            if (std::popcount(images) == point_count) {
                found_projection = true;
                break;
            }
        }
        if (!found_projection) {
            projection_obstruction = true;
            std::printf("no transversal projection, rank %d, volume %d in fibre %d; columns",
                        rank_target, counts[t], t);
            for (auto a : columns) std::printf(" %d", a);
            std::puts("");
            std::fflush(stdout);
        }
    }
}

void iterate(int j, int next) {
    if (j == 8) {
        count_fibres();
    } else if (next < rank_target && j == pivots[next]) {
        columns[j] = (next == 0 ? 1 : next == 1 ? 3 : 9);
        iterate(j + 1, next + 1);
    } else {
        const int q[] = {1, 3, 9, 27};
        for (int x = 0; x < q[next]; ++x) {
            columns[j] = x;
            iterate(j + 1, next);
        }
    }
}

int main() {
    setup();
    rank_target = 2;
    for (pivots[0] = 0; pivots[0] < 8; ++pivots[0])
        for (pivots[1] = pivots[0] + 1; pivots[1] < 8; ++pivots[1])
            iterate(0, 0);
    std::printf("rank 2: systems %llu, nonempty sound fibres %llu, max %d, max dimension %d\n",
                (unsigned long long)systems, (unsigned long long)fibres, best_size, best_dimension);
    systems = fibres = 0;
    best_size = best_dimension = 0;
    rank_target = 3;
    for (pivots[0] = 0; pivots[0] < 8; ++pivots[0])
        for (pivots[1] = pivots[0] + 1; pivots[1] < 8; ++pivots[1])
            for (pivots[2] = pivots[1] + 1; pivots[2] < 8; ++pivots[2])
                iterate(0, 0);
    std::printf("rank 3: systems %llu, nonempty sound fibres %llu, max %d, max dimension %d\n",
                (unsigned long long)systems, (unsigned long long)fibres, best_size, best_dimension);
}
