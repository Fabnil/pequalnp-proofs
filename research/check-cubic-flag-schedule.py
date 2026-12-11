from importlib import import_module
from itertools import product
from random import Random


Packet = import_module('check-cubic-target-signed').Packet


class FlagSchedule(Packet):
    def __init__(self, run, ordinal_bits):
        super().__init__(run, 0)
        self.ordinal_bits = ordinal_bits

    def signed_right(self, work, slot, sign, writer):
        h, gamma, c, v, d, target, error = writer
        assert sign == v
        nominal = error ^ gamma ^ (c & (1 ^ h))
        after, scratch = self.right(work, slot, sign, 0, nominal)
        u = self.split(work)[2] // 2
        mismatches = [gamma & (1 ^ h), 1 ^ v ^ (h & (1 ^ gamma)) ^ d,
                      (u & 1) ^ d ^ h]
        mismatches += [gamma & (((u >> (j + 1)) ^ (target >> j)) & 1)
                       for j in range(self.ordinal_bits)]
        for j, mismatch in enumerate(mismatches):
            scratch[3 * self.run + 1 + j] ^= mismatch
        return after, scratch

    def first_left(self, state, sign, writer):
        h, gamma, c, v, d, target, error = writer
        nominal = error ^ gamma ^ (c & (1 ^ h))
        return self.left(*state, sign, nominal)

    def signed_block(self, state, sign, writer):
        h, gamma, c, v, d, target, error = writer
        nominal = error ^ gamma ^ (c & (1 ^ h))
        work, scratch = state
        for _ in range(self.phase):
            work, scratch = self.left(work, scratch, sign, nominal)
        for slot in range(self.phase):
            work, scratch = self.signed_right(work, slot, sign, writer)
        return work, scratch


def writers(candidates):
    for direction, target, good in candidates:
        bad_table = (0, 1, 1, 0)
        for h, gamma in product(range(2), repeat=2):
            for challenge in range(4):
                error = 0 if good else bad_table[challenge]
                for c, v in product(range(2), repeat=2):
                    yield h, gamma, c, v, direction, target, error


def first_checkpoint(packet, state, index, writer):
    work, scratch = packet.first_left(state, index % 2, writer)
    w = work - 2 * packet.m - (packet.K if index % 2 else 0)
    return w // 2, scratch


def check():
    r = Random(209569)
    scenarios = []
    for v, d, f in product(range(1, 4), range(2), range(2)):
        scenarios.append((v, d, f, v, True))
    for _ in range(18):
        v = r.randrange(1, 7)
        scenarios.append((v, r.randrange(2), r.randrange(2), r.randrange(1, 7), bool(r.randrange(2))))
    packet = FlagSchedule(8, 3)
    total = 0
    fixed_checkpoint_scratch = None
    zero_writer = (0, 0, 0, 0, 0, 0, 0)
    for value, direction, flag, target, has_valid in scenarios:
        candidates = [(0, 0, False), (direction, target, has_valid), (1, 7, False), (1, 7, False)]
        schedule = [*writers(candidates), zero_writer]
        u = 2 * value + flag
        state = packet.start(u, 0, 0, 0)
        for i, metadata in enumerate(schedule):
            state = packet.signed_block(state, i % 2, metadata)
            total += 1
        next_writer = (0, 0, 0, 1, 0, 0, 0)
        after, boundary_scratch = first_checkpoint(packet, state, len(schedule), next_writer)
        expected = value + (1 - 2 * direction) * int(has_valid and value == target)
        assert after == 2 * expected + 1, (scenarios, after, expected)
        if fixed_checkpoint_scratch is None:
            fixed_checkpoint_scratch = boundary_scratch
        assert fixed_checkpoint_scratch == boundary_scratch
    print('Complete flag schedule scenarios:', len(scenarios))
    print('Exact raw blocks:', total)
    print('Common checkpoint scratch verified')


if __name__ == '__main__':
    check()
