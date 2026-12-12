from random import Random


class Decoder:
    def __init__(self, D):
        self.D = D
        self.P = 8 * D
        self.e = 6 * D - 1
        self.k = 2 * D - 1
        self.m = 1 << self.k
        self.M = self.m << self.e
        self.K = self.m - (1 << D)
        self.N = 8 * self.m * self.M
        self.q = self.e + 2

    def rho(self, s):
        return (s // self.D) & 1

    def base(self, sign):
        return [sign ^ self.rho(self.e + 1 - i) for i in range(1, self.e + 1)]

    def left(self, X, rails, reflect, bottom):
        if reflect:
            change = max(2 * X + rails[0] - self.N, 0)
            prefix = rails[1:] if X >= self.N // 2 else [0] * (self.q - 1)
        else:
            change = min(2 * X + rails[0], self.N - 1)
            prefix = rails[1:] if X < self.N // 2 else [1] * (self.q - 1)
        return change, prefix + [bottom]

    def right(self, X, slot, sign, normalize_flip, bottom, test):
        V, suffix = divmod(X, 2 * self.m)
        B, T = divmod(suffix, self.m)
        A = V & 1
        mode = sign ^ self.rho(slot)
        next_V = V - self.M if V >= 2 * self.M else V // 2
        next_B = (A | B) if mode else (A & B)
        low = T // 2 if B == sign else (self.m // 2 - 1 if sign else 0)
        next_T = self.m // 2 * (A ^ B ^ mode) + low
        rails = [sign ^ normalize_flip] + self.base(sign) + [bottom]
        rails[1] = 1 - B
        if B != sign:
            for j in range(self.k):
                rails[j + 3] = (T >> (self.k - 1 - j)) & 1
        for j in range(self.D - 1):
            rails[3 * self.D + 1 + j] ^= ((T >> (j + 1)) ^ (test >> j)) & 1
        return 2 * self.m * next_V + self.m * next_B + next_T, rails

    def block(self, state, sign, reflect, normalize_flip, bottom, test):
        for _ in range(self.P):
            state = self.left(*state, reflect, bottom)
        for slot in range(self.P):
            state = self.right(state[0], slot, sign, normalize_flip, bottom, test)
        return state


def check():
    checks = 0
    rand = Random(6891)
    for D in (2, 4, 8):
        d = Decoder(D)
        for J in (2, 4, 8):
            for salt in range(3):
                images = []
                for start in ([0, [0] * d.q], [d.N - 1, [1] * d.q],
                              [rand.randrange(d.N), [rand.randrange(2) for _ in range(d.q)]]):
                    state = start
                    for j in range(3 * J):
                        a, b = (j // (2 * J)) & 1, (j // J) & 1
                        sign = (j & 1) ^ a ^ b
                        bottom = ((j & 3) == 3) ^ (salt & 1)
                        test = (17 * j + 3 * salt) & ((1 << (D - 1)) - 1)
                        state = d.block(state, sign, 1 - a, 1 - b, bottom, test)
                        if j == 2 * J - 1:
                            assert state[0] == d.m - (1 << (D - 1))
                        if a and j & 1:
                            assert state[0] == d.m
                        checks += 1
                    assert state[0] == d.m and state[1][:3] == [1, 0, 1]
                    after_dummy = d.block(state, 0, 0, 0, salt % 2, salt)
                    assert after_dummy[0] == d.m + d.K // 2 + 1
                    images.append(after_dummy)
                    checks += 1
                assert images[0] == images[1] == images[2]
    print('Verified startup blocks from extrema and intermediate states:', checks)


if __name__ == '__main__':
    check()
