from itertools import product
from random import Random


class Packet:
    def __init__(self, D):
        self.D = D
        self.phase = 4 * D
        self.e = D
        self.k = 3 * D - 2
        self.m = 1 << self.k
        self.M = self.m << self.e
        self.K = self.m - (1 << (D - 1))
        self.limit = 8 * self.m * self.M

    def right(self, work, slot, sign, next_carry, checks):
        V, low = divmod(work, 2 * self.m)
        B, T = divmod(low, self.m)
        A = V % 2
        late = slot >= self.phase // 2
        next_V = V - self.M if V >= 2 * self.M else V // 2
        if late and sign:
            next_B, emit, lower = A, 0, B * (T // 2)
            marker = B
        else:
            reverse = late or sign
            next_B = (A | B) if reverse else (A & B)
            emit = A ^ B ^ reverse
            lower = T // 2 if B == sign else sign * (self.m // 2 - 1)
            marker = sign
        next_work = 2 * self.m * next_V + self.m * next_B + self.m // 2 * emit + lower
        scratch = [sign, marker] + [sign] * (self.e - 1) + [next_carry]
        for offset, (uses_work, value) in enumerate(checks, start=2):
            if uses_work:
                # value is (raw tail bit, expected bit).
                index, expect = value
                error = ((T // 2) >> index & 1) ^ expect
                scratch[offset] = (sign + (1 - B - sign) * error) % 3
            else:
                scratch[offset] ^= value
        assert set(scratch) <= {0, 1}
        return next_work, scratch

    def packet(self, state, sign, next_carry, checks):
        work, scratch = state
        for _ in range(self.phase):
            head = scratch[0]
            scratch = ([1] * (self.e + 1) if work >= self.limit // 2 else scratch[1:]) + [next_carry]
            work = min(2 * work + head, self.limit - 1)
        for slot in range(self.phase):
            work, scratch = self.right(work, slot, sign, next_carry, checks)
        return work, scratch

    def half(self, u, sign):
        return self.m + u + sign * (self.K // 2)

    def seed(self, u, sign, carry, checks):
        previous = 1 - sign
        tail = 2 * u if previous else self.K + 2 * u + 1
        work = 2 * self.m + self.m * previous + tail
        return self.right(work, self.phase - 1, previous, carry, checks)


def check_order():
    packet = Packet(3)
    pairs = 0
    checks = [(True, (0, 1))]
    for base, sign, late in product((0, packet.M, 2 * packet.M), range(2), range(2)):
        start = 2 * packet.m * base
        previous = None
        for work in range(start, start + 4 * packet.m):
            result = packet.right(work, late * (packet.phase // 2), sign, 0, checks)
            if previous is not None:
                assert previous <= result
                pairs += 1
            previous = result
    return pairs


def check_packets():
    packet = Packet(8)
    rng = Random(98143)
    cases = 0
    moved = 0
    for u, sign, nominal, mismatch, pure in product(range(16), range(2), range(2), range(2), range(2)):
        expected = u + (-1)**sign * (nominal and not mismatch and not pure)
        if not 0 <= expected < 16:
            continue
        checks = [(False, pure)] + [(True, (i, (u ^ mismatch) >> i & 1)) for i in range(4)]
        seed = packet.seed(u, sign, sign ^ nominal, checks)
        after = packet.packet(seed, sign, rng.randrange(2), [])
        assert after[0] == packet.half(expected, 1 - sign)
        moved += u != expected
        cases += 1
    return cases, moved


def check_candidate():
    checked = 0
    for u, direction, valid in product(range(12), range(2), (False, True)):
        for target in range(1, 5):
            actual = u
            for h, gamma in product(range(2), repeat=2):
                for residue in ([0] if valid else [0, 2, 1, 0]):
                    for c1, c2, parity in product(range(2), repeat=3):
                        next_sign = 1 - parity
                        want_sign = direction ^ (h & (1 - gamma))
                        want_flag = direction ^ h
                        if gamma and not h:
                            continue
                        if (next_sign, want_flag, target) != (want_sign, actual % 2, actual // 2):
                            continue
                        base = (1 - gamma) * (1 - parity) + gamma * parity
                        carry = (residue + base + (1 - h) * (c1 - c2)) ** 2 % 3
                        if carry != next_sign:
                            actual += (-1)**next_sign
            if u // 2 != target:
                expected = u
            elif valid:
                expected = 2 * (target + (-1)**direction) + direction
            else:
                expected = 2 * target + direction
            assert actual == expected
            checked += 1
    return checked


if __name__ == "__main__":
    print("Adjacent raw right-work comparisons:", check_order())
    blocks, moved = check_packets()
    print("Guarded physical packets:", blocks, "(moves:", moved, ")")
    print("Trace candidate updates:", check_candidate())
