#include <cassert>
#include <iostream>
#include <cstdint>

int main() {
  for (int M : {2, 4, 8, 16}) {
    const int w = 2 * M;
    const uint64_t queue_mask = (uint64_t{1} << w) - 1;
    const uint64_t hi = uint64_t{1} << w;
    int checked = 0;
    for (int g = 0; g < M; ++g) {
      int parity = __builtin_parity(g);
      for (int q = 0; q < 2; ++q) {
        auto update = [&](uint64_t state, int t) {
          int phase = M <= t && t < 3 * M;
          uint64_t control = state >> w;
          uint64_t queue = state & queue_mask;
          uint64_t upper;
          if ((queue >> (w - 1)) == static_cast<uint64_t>(phase)) {
            upper = queue & (queue_mask >> 1);
          } else {
            upper = control ? queue_mask >> 1 : 0;
            control = phase ^ 1;
          }
          int bit = q ^ __builtin_parity((t % M) & g) ^ ((t / M) & parity) ^ ((t / (2 * M)) & 1);
          return (control << w) | (upper << 1) | bit;
        };
        auto end = [&](uint64_t state) {
          for (int t = 0; t < 4 * M; ++t) state = update(state, t);
          return state;
        };
        uint64_t a = end(0), e = end(hi), d = end(hi | (hi >> 1));
        assert(a != e && a != d && e != d);
        ++checked;
      }
    }
    std::cout << "M=" << M << ": three distinct endpoints in all " << checked
              << " slope/colour cases\n";
  }
}
