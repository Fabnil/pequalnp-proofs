from itertools import product
from random import Random


class Packet:
    def __init__(self, run, bits):
        self.run = run
        self.bits = bits
        self.phase = 8 * run
        self.k = 2 * run - 1
        self.e = 6 * run - 1
        self.m = 1 << self.k
        self.M = self.m << self.e
        self.K = self.m - (1 << run)
        self.limit = 8 * self.m * self.M
        self.q = self.e + 2

    def mode(self, slot):
        return (slot // self.run) % 2

    def pad(self, sign, index):
        return sign ^ self.mode(self.e + 1 - index)

    def split(self, work):
        word, bottom = divmod(work, 2 * self.m)
        flag, tail = divmod(bottom, self.m)
        return word, flag, tail

    def left(self, work, scratch, sign, enable):
        bottom = 1 ^ sign ^ enable
        high = [1] * (self.q - 1) if work >= self.limit // 2 else scratch[1:]
        return min(2 * work + scratch[0], self.limit - 1), high + [bottom]

    def right(self, work, slot, sign, target, enable):
        V, B, T = self.split(work)
        A = V % 2
        next_V = V - self.M if V >= 2 * self.M else V // 2
        carry_sign = sign ^ self.mode(slot)
        next_B = (A | B) if carry_sign else (A & B)
        low = T // 2 if B == sign else ((self.m // 2 - 1) if sign else 0)
        next_T = self.m // 2 * (A ^ B ^ carry_sign) + low
        scratch = [sign] + [self.pad(sign, i) for i in range(1, self.e + 1)]
        scratch[1] = 1 - B
        if B != sign:
            for i in range(self.k):
                scratch[i + 2] = (T >> (self.k - 1 - i)) % 2
        for j in range(self.bits):
            scratch[3 * self.run + 1 + j] ^= ((T >> (j + 1)) ^ (target >> j)) & 1
        scratch.append(1 ^ sign ^ enable)
        return 2 * self.m * next_V + self.m * next_B + next_T, scratch

    def half_code(self, sign, u):
        return self.m + (self.K // 2 if sign else 0) + u

    def start(self, u, sign, target, enable):
        previous = 1 - sign
        prebridge_tail = self.K + 2 * u + 1 if not previous else 2 * u
        work = 2 * self.m + previous * self.m + prebridge_tail
        return self.right(work, self.phase - 1, previous, target, enable)

    def block(self, state, sign, next_target, next_enable):
        work, scratch = state
        for _ in range(self.phase):
            work, scratch = self.left(work, scratch, sign, next_enable)
        for slot in range(self.phase):
            work, scratch = self.right(work, slot, sign, next_target, next_enable)
        return work, scratch


def check_local_order():
    comparisons = 0
    for run, bits in ((2, 1), (4, 3)):
        p = Packet(run, bits)
        slot_by_mode = (0, run)
        for sign, mode, target, enable in product(range(2), range(2), range(1 << bits), range(2)):
            # At low-half inputs, equal right outputs can only occur inside a pair of V's.
            for v in (0, p.M, 2 * p.M):
                previous = None
                for pattern in range(4 * p.m):
                    now = p.right(2 * p.m * v + pattern, slot_by_mode[mode], sign, target, enable)
                    assert previous is None or previous <= now
                    previous = now
                    comparisons += 1
    return comparisons


def check_commands():
    total = 0
    transitions = 0
    for run, bits in ((2, 1), (4, 3)):
        p = Packet(run, bits)
        values = range(1 << bits)
        for sign, u, target, enable, next_target, next_enable in product(
            range(2), values, values, range(2), values, range(2)
        ):
            v = u + (1 - 2 * sign) * int(u == target and enable)
            if v not in values:
                continue
            state = p.start(u, sign, target, enable)
            assert state[0] == p.half_code(sign, u)
            after = p.block(state, sign, next_target, next_enable)
            assert after == p.start(v, 1 - sign, next_target, next_enable)
            assert after[0] == p.half_code(1 - sign, v)
            total += 1
            transitions += int(u != v)
    rng = Random(1009)
    for bits in (5, 8):
        p = Packet(2 ** bits.bit_length(), bits)
        for _ in range(12):
            u = rng.randrange(1 << bits)
            sign, target, enable = rng.randrange(2), u, 0
            state = p.start(u, sign, target, enable)
            for _ in range(32):
                v = u + (1 - 2 * sign) * int(u == target and enable)
                next_target = v if rng.randrange(2) else rng.randrange(1 << bits)
                next_enable = rng.randrange(2)
                if next_target == (0 if sign == 0 else (1 << bits) - 1):
                    next_enable = 0
                state = p.block(state, sign, next_target, next_enable)
                assert state == p.start(v, 1 - sign, next_target, next_enable)
                assert state[0] == p.half_code(1 - sign, v)
                total += 1
                transitions += int(u != v)
                u, sign, target, enable = v, 1 - sign, next_target, next_enable
    return total, transitions


if __name__ == '__main__':
    print('Ordered local right inputs:', check_local_order())
    total, transitions = check_commands()
    print('Exact guarded blocks:', total)
    print('Blocks that actually moved:', transitions)
