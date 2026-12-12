"""Replay the local ghost tables and actual endpoints of a two-test instance."""

from functools import lru_cache


STATE_COUNT = 128
TEST_COUNT = 2
PLATEAU_LENGTH = 8 << (TEST_COUNT + 3)


def parity(value):
    return bin(value).count("1") % 2


def address_bits(value):
    return [(value >> i) & 1 for i in range(TEST_COUNT)]


def reverse_value(bits):
    return sum(bit << (len(bits) - 1 - i) for i, bit in enumerate(bits))


def test_pairs(candidate):
    a, b = address_bits(candidate)
    return ((a, b), (b, a ^ 1))


def abstract_fields(address):
    mask = (1 << TEST_COUNT) - 1
    return address >> (2 * TEST_COUNT), (address >> TEST_COUNT) & mask, address & mask


@lru_cache(None)
def labels(address, stage):
    candidate, x, y = abstract_fields(address)
    pairs = test_pairs(candidate)
    beta = [
        xb ^ mb ^ yb
        for xb, (_, mb), yb in zip(reversed(address_bits(x)), pairs, address_bits(y))
    ]
    previous = 0
    color = 0
    for (first, _), bit in zip(pairs, beta):
        color ^= (first ^ previous) & bit
        previous = first
    stage_low = stage & 1
    stage_high = stage >> 1
    phase = 1 ^ stage_low ^ stage_high
    coarse = beta + [1 ^ stage_low, 1 ^ stage_high]
    coarse.append(parity(sum(bit << i for i, bit in enumerate(coarse))))
    slope = sum(bit << i for i, bit in enumerate(coarse))
    residue = 6 if stage_high else 0
    return phase, color, residue, slope


@lru_cache(None)
def table(phase, color, residue, slope):
    states = list(range(STATE_COUNT))
    for slot in range(PLATEAU_LENGTH):
        sign = phase ^ ((slot >> 2) & 1)
        emitted = color ^ parity(residue & slot) ^ parity(slope & (slot >> 3))
        next_states = []
        for state in states:
            control, queue = divmod(state, 64)
            if queue >> 5 == sign:
                upper = 32 * control + (queue & 31)
            else:
                upper = 32 * (1 - sign) + 31 * control
            next_states.append(2 * upper + emitted)
        assert next_states == sorted(next_states)
        states = next_states
    return tuple(states)


def plateau(address, stage, virtual=False):
    phase, color, residue, slope = labels(address, stage)
    if virtual and slope == 0:
        slope = 3
    return table(phase, color, residue, slope)


def image(mapping):
    return sorted(set(mapping))


def through(first, second, inputs):
    return [second[first[value]] for value in inputs]


def main():
    total = 0
    ordinary_rank_losses = 0
    for candidate in range(1 << TEST_COUNT):
        pairs = test_pairs(candidate)
        sentinel_x = reverse_value([1 ^ pair[1] for pair in pairs])
        sentinel = (sentinel_x << TEST_COUNT) | ((1 << TEST_COUNT) - 1)
        created = 0
        state = 64
        for low in range(1 << (2 * TEST_COUNT)):
            address = (candidate << (2 * TEST_COUNT)) | low
            _, x, y = abstract_fields(address)
            flag_x = reverse_value([yb ^ pair[1] for yb, pair in zip(address_bits(y), pairs)])
            flagged = x == flag_x
            stages = [labels(address, stage) for stage in range(4)]
            assert [slot[-1] == 0 for slot in stages] == [False, False, False, flagged]
            if low <= sentinel:
                for stage in range(1 if low == sentinel else 4):
                    state = plateau(address, stage)[state]
            if stages[0][1]:
                maps = [plateau(address, stage) for stage in range(4)]
                actual = image(maps[0])
                for mapping in maps[1:]:
                    actual = [mapping[state] for state in actual]
                final_order = image(maps[-1])
                assert [final_order.index(state) for state in actual] == [0, 1, 1]
                ordinary_rank_losses += 1
            if not flagged or low >= sentinel:
                continue
            assert low + 1 < sentinel
            left = plateau(address, 2)
            writer = plateau(address, 3)
            shadow = plateau(address, 3, virtual=True)
            right = plateau(address + 1, 0)
            emitters = image(left)
            receivers = image(right)
            color = labels(address + 1, 0)[1]
            assert emitters == [0, 60, 124]
            assert receivers == ([31, 79, 127] if color else [0, 64, 126])
            assert through(shadow, right, emitters) == receivers
            actual = through(writer, right, emitters)
            assert actual == (receivers if color else [0, 0, 64])
            created += actual != receivers
            total += 1
        valid = all(first or second for first, second in pairs)
        assert (created == 0) == valid
        assert state == (64 if valid else 0)
        print(f"Candidate {candidate}: {created} pre-sentinel created events; endpoint {state}")
    print(f"Checked the physical triplet at all {total} pre-sentinel flagged sources")
    print(f"Checked {ordinary_rank_losses} entirely ordinary quadruples with composite 011")


if __name__ == "__main__":
    main()
