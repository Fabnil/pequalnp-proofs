#include <array>
#include <cassert>
#include <iostream>
#include <cstdint>

int main() {
  constexpr int M = 8;
  std::array<unsigned, 2> ruled_out{};
  std::array<unsigned, 2> rank_three{};
  uint32_t noise = 1;
  for (int w : {5, 6, 7}) {
    const int delta = M - w;
    const unsigned top = 1u << w;
    for (unsigned taps = 0; taps < top / 2; ++taps) {
      const int parity = __builtin_parity(taps);
      for (int C = 0; C < 2; ++C) {
        for (int e = 0; e < 2; ++e) {
          for (int pattern = 0; pattern < 4; ++pattern) {
            int a[2] = {pattern >> 1, pattern & 1};
            for (int trial = 0; trial < 16; ++trial) {
              std::array<int, 2 * M + 1> J;
              for (auto &bit : J) {
                noise = noise * 1664525u + 1013904223u;
                bit = noise >> 31;
              }
              for (int block = 0; block < 2; ++block) {
                int sign = e ^ block;
                int first = sign ^ 1 ^ a[block] ^ (C & sign) ^ (parity & sign);
                for (int i = 0; i < delta; ++i)
                  J[block * M + i] = first;
                J[block * M + delta] = first ^ C;
              }
              auto run = [&](unsigned state) {
                for (int t = 0; t <= 2 * M; ++t) {
                  int sign = e ^ (t >= M && t < 2 * M);
                  unsigned queue = state & (top - 1);
                  unsigned control = state / top;
                  unsigned upper;
                  if ((queue >> (w - 1)) == unsigned(sign)) {
                    upper = queue & (top / 2 - 1);
                  } else {
                    upper = control ? top / 2 - 1 : 0;
                    control = 1 ^ sign;
                  }
                  state = control * top + 2 * upper
                        + (J[t] ^ (C & control) ^ __builtin_parity(taps & upper));
                }
                return state;
              };
              unsigned left = 0, current = run(0), last = run(2 * top - 1);
              int rank = 1;
              while (current < last) {
                unsigned lo = left + 1, hi = 2 * top - 1;
                while (lo < hi) {
                  unsigned mid = (lo + hi) / 2;
                  if (run(mid) > current) hi = mid;
                  else lo = mid + 1;
                }
                left = lo;
                current = run(lo);
                ++rank;
              }
              if (a[1] != (a[0] ^ C)) {
                assert(rank <= 2);
                ++ruled_out[C];
              }
              if (rank >= 3) ++rank_three[C];
            }
          }
        }
      }
    }
  }
  for (int C = 0; C < 2; ++C) {
    std::cout << "C=" << C << ": " << ruled_out[C] << " forbidden-mode rank drops; "
              << rank_three[C] << " rank >=3 checks\n";
  }
}
