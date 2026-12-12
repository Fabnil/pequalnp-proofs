from pathlib import Path
from random import Random
import runpy


base = Path(__file__).with_name("check-cubic-target-signed.py")
if not base.exists():
    base = Path.cwd() / "research" / base.name
Packet = runpy.run_path(str(base))["Packet"]


class RankPacket(Packet):
    def transition(self, state, sign, a, b, guard, errors, full=True):
        D = self.run
        work, scratch = state
        for _ in range(self.phase):
            work, scratch = self.left(work, scratch, sign, guard)
        if not full:
            return work, scratch

        shadow = [i for i in range(3, 2 * D + 3) if i != D + 1]
        for slot in range(self.phase):
            _, carry, tail = self.split(work)
            work, _ = self.right(work, slot, sign, 0, guard)
            scratch = [sign ^ ((1 - a) & b)]
            scratch += [self.pad(sign, i) for i in range(1, self.e + 1)]
            scratch[1] = 1 - carry
            scratch[2] ^= (sign & (1 ^ a ^ b)) ^ ((1 - a) & (1 - b))
            scratch[D + 1] ^= (sign & (1 ^ a ^ b)) ^ (a & b)
            if carry != sign:
                for bit, row in enumerate(shadow):
                    scratch[row] = (tail >> (self.k - 1 - bit)) & 1
            for index, error in enumerate(errors):
                scratch[3 * D + 1 + index] ^= error
            scratch.append(1 ^ sign ^ guard)
        return work, scratch


def sample_states(packet, rng):
    m, N = packet.m, packet.limit
    work_cases = [0, m // 2 - 1, m // 2, m - 1, m, m + 1,
                  3 * m // 2 - 1, 3 * m // 2, 2 * m - 1, 2 * m, N - 1]
    work_cases.extend(rng.randrange(2 * m) for _ in range(25))
    work_cases.extend(rng.randrange(N) for _ in range(8))
    return [(work, scratch) for work in work_cases for scratch in (
        [0] * packet.q, [1] * packet.q,
        [rng.randrange(2) for _ in range(packet.q)],
    )]


def distinct(states):
    return [(work, list(scratch)) for work, scratch in
            sorted({(work, tuple(scratch)) for work, scratch in states})]


def check_basin_and_ramp():
    rng = Random(17439)
    packet = RankPacket(4, 0)
    U = 1 << (packet.run - 1)
    J = 1 << (2 * U + 8).bit_length()
    states = sample_states(packet, rng)
    checked_starts = len(states)
    packets_exercised = 0
    for b in (0, 1):
        for block in range(J):
            sign = 1 ^ (block & 1)
            guard = rng.randrange(2)
            errors = [rng.randrange(2) for _ in range(packet.run)]
            packets_exercised += len(states)
            states = distinct(packet.transition(s, sign, 0, b, guard, errors) for s in states)
        assert len(states) == 2
        assert states[0][0] == packet.m
        assert states[1][0] >= 2 * packet.m
    assert states[0][1][:3] == [1, 0, 1]

    live, upper = [packet.transition(s, 0, 1, 0, 0, []) for s in states]
    assert live[0] == packet.half_code(1, 1)
    assert upper[0] >= 2 * packet.m

    # Test both possible logical endpoints of the source compiler.
    for accepted in (False, True):
        lower, high = live, upper
        u = 1
        for block in range(1, J):
            sign = block & 1
            guard = int(accepted and block in (1, 3))
            errors = [1] if block == J - 1 else []
            lower = packet.transition(lower, sign, 1, 0, guard, errors)
            high = packet.transition(high, sign, 1, 0, guard, errors)
            if accepted and block in (2, 4):
                u += 1
            assert lower[0] == packet.half_code(1 - sign, u)
        assert u == (3 if accepted else 1)
        r = U - 3
        for block in range(2 * r + 2):
            sign = block & 1
            guard = rng.randrange(2)
            errors = [rng.randrange(2) for _ in range(packet.run)]
            lower = packet.transition(lower, sign, 1, 1, guard, errors)
            high = packet.transition(high, sign, 1, 1, guard, errors)
            if accepted and block == 2 * r:
                assert lower[0] == 3 * packet.m // 2
            if accepted and block == 2 * r + 1:
                assert lower[0] >= 2 * packet.m
        lower = packet.transition(lower, 0, 1, 1, 0, [], full=False)
        high = packet.transition(high, 0, 1, 1, 0, [], full=False)
        assert (lower == high) == accepted
    return checked_starts, packets_exercised


if __name__ == "__main__":
    starts, packets = check_basin_and_ramp()
    print("Selected raw starts, including both extrema and basin boundaries:", starts)
    print("Drift and growth packets on distinct states:", packets)
    print("Exact source and ramp tests: rejection remains rank two; acceptance merges both raw states.")
