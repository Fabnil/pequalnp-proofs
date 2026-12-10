#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <vector>

using Table = std::array<int, 256>;
using Image = std::vector<int>;

int composedRank(const Image& first, const Table& second) {
    int rank = 0;
    int previous = -1;
    for (int value : first) {
        const int next = second[value];
        if (next != previous) {
            ++rank;
        }
        previous = next;
    }
    return rank;
}

int main(int argc, char** argv) {
    const int queueBits = argc == 1 ? 6 : std::atoi(argv[1]);
    if (queueBits < 5 || queueBits > 7) {
        return 2;
    }
    const int halfWidth = 1 << queueBits;
    const int upperQueueWidth = halfWidth / 2;
    const int width = 2 * halfWidth;
    int counts[6][6] = {};
    int examples[6][6][3] = {};
    for (int tap = 0; tap < halfWidth; ++tap) {
        int letter[2][2][256];
        for (int sign = 0; sign < 2; ++sign) {
            for (int clock = 0; clock < 2; ++clock) {
                for (int input = 0; input < width; ++input) {
                    const int control = input >> queueBits;
                    const int head = (input >> (queueBits - 1)) & 1;
                    const int upper = head == sign
                        ? upperQueueWidth * control + (input & (upperQueueWidth - 1))
                        : upperQueueWidth * (1 - sign) + (upperQueueWidth - 1) * control;
                    const int feedback = clock ^ __builtin_parity(tap & upper);
                    letter[sign][clock][input] = 2 * upper + feedback;
                }
            }
        }

        Table run[2][256];
        Image image[2][256];
        for (int sign = 0; sign < 2; ++sign) {
            for (int mask = 0; mask < 256; ++mask) {
                for (int input = 0; input < width; ++input) {
                    int state = input;
                    for (int slot = 0; slot < 8; ++slot) {
                        state = letter[sign][(mask >> slot) & 1][state];
                    }
                    run[sign][mask][input] = state;
                    Image& outputs = image[sign][mask];
                    if (!outputs.empty() && outputs.back() > state) {
                        return 1;
                    }
                    if (outputs.empty() || outputs.back() < state) {
                        outputs.push_back(state);
                    }
                }
            }
        }

        for (int first = 0; first < 128; ++first) {
            for (int second = 0; second < 256; ++second) {
                int lower = composedRank(image[0][first], run[1][second]);
                int upper = composedRank(image[0][first ^ 255], run[1][second ^ 255]);
                if (lower > upper) {
                    std::swap(lower, upper);
                }
                if (upper > 4 || (upper == 4 && lower > 2)) {
                    std::printf("violation: taps %d, run masks %d,%d, ranks %d,%d\n",
                                tap, first, second, lower, upper);
                    return 1;
                }
                if (counts[lower][upper] == 0) {
                    examples[lower][upper][0] = tap;
                    examples[lower][upper][1] = first;
                    examples[lower][upper][2] = second;
                }
                ++counts[lower][upper];
            }
        }
    }

    int total = 0;
    for (int lower = 1; lower <= 4; ++lower) {
        for (int upper = lower; upper <= 4; ++upper) {
            if (counts[lower][upper] != 0) {
                const int* example = examples[lower][upper];
                std::printf("ranks (%d,%d): %d pairs, example taps %d and masks %d,%d\n",
                            lower, upper, counts[lower][upper],
                            example[0], example[1], example[2]);
                total += counts[lower][upper];
            }
        }
    }
    std::printf("Checked %d complementary pairs. No opposite-low violation.\n", total);
}
