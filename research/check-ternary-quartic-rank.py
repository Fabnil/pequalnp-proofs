from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from random import Random


HERE = Path(__file__).resolve().parent
PACKET = HERE / 'check-ternary-quartic-packet.py'
if not PACKET.exists():
    PACKET = HERE.parent / 'f3-quartic-wave' / PACKET.name
spec = spec_from_file_location('ternary_packet', PACKET)
base = module_from_spec(spec)
spec.loader.exec_module(base)


class RankPacket(base.Packet):
    def __init__(self, d):
        super().__init__(d)
        self.e = d + 4
        self.k = 3*d - 6
        self.m = 1 << self.k
        self.M = self.m << self.e
        self.K = self.m - (1 << (d - 5))
        self.limit = 8*self.m*self.M
        self.max_u = (1 << (d - 6)) - 1

    def sweep_right(self, state, sign, carry, checks=(), prep=False):
        work, rails = state
        for slot in range(self.phase):
            old_work = work
            work, rails = self.right(work, slot, sign, carry, checks)
            if prep:
                old_upper = old_work // (2*self.m)
                work = 2*self.m*old_upper + work % (2*self.m)
        return work, rails

    def sweep_left(self, state, carry, prep=False):
        work, rails = state
        for _ in range(self.phase):
            if prep:
                work = self.limit-1 if work >= 3*self.limit//4 else self.limit//2
                rails = [0]*(self.e+1) + [carry]
            else:
                high = [1]*(self.e+1) if work >= self.limit//2 else rails[1:]
                work = min(2*work + rails[0], self.limit-1)
                rails = high + [carry]
        return work, rails


def check_presets(packet, random):
    boundary = 3*packet.limit//4
    starts = [0, boundary-1, boundary, packet.limit-1]
    starts += [random.randrange(packet.limit) for _ in range(4)]
    outputs = {}
    for start in starts:
        rails = [random.randrange(2) for _ in range(packet.e+2)]
        state = start, rails
        for j in range(4):
            sign, carry = j % 2, (j // 2) % 2
            state = packet.sweep_right(state, sign, carry, prep=True)
            state = packet.sweep_left(state, carry, prep=True)
        high = start >= boundary
        assert state[0] == (packet.limit-1 if high else packet.limit//2)
        assert outputs.setdefault(high, state) == state
    assert len(outputs) == 2
    return outputs, len(starts)


def check_entry(packet, random):
    for _ in range(8):
        checks = [(True, (0, random.randrange(2))), (False, random.randrange(2))]
        carry = random.randrange(2)
        state = packet.seed(packet.max_u, 0, 1, ())
        state = packet.sweep_left(state, carry)
        state = packet.sweep_right(state, 0, carry, checks)
        assert state[0] == 3*packet.m//2
        state = packet.sweep_left(state, carry)
        state = packet.sweep_right(state, 1, carry, checks)
        assert state[0] >= 2*packet.m
        state = packet.sweep_left(state, carry)
        assert state == (packet.limit-1, [1]*(packet.e+1) + [carry])
    return 8


def check_ramp(packet, presets, accept):
    states = [packet.sweep_right(presets[high], 0, 1) for high in (False, True)]
    assert states[0][0] == packet.m + packet.K//2
    assert states[1][0] >= 2*packet.m
    states = [packet.sweep_left(state, 1) for state in states]
    u = 0
    for j in range(1, 2*(packet.max_u+1)+2):
        sign = j % 2
        next_carry = (1-sign) ^ int(sign == 1 and accept)
        states = [packet.sweep_right(state, sign, next_carry) for state in states]
        u += int(sign == 0 and accept)
        if u <= packet.max_u:
            assert states[0][0] == packet.half(u, 1-sign)
        assert states[1][0] >= 2*packet.m
        states = [packet.sweep_left(state, next_carry) for state in states]
        if u <= packet.max_u:
            assert states[0] != states[1]
    assert (states[0] == states[1]) == accept
    return 2*(packet.max_u+1)+2


if __name__ == '__main__':
    random = Random(20471)
    entry_cases = preset_cases = ramp_blocks = 0
    for width in (8, 16, 32):
        packet = RankPacket(width)
        presets, checked = check_presets(packet, random)
        preset_cases += checked
        entry_cases += check_entry(packet, random)
        if width <= 16:
            ramp_blocks += sum(check_ramp(packet, presets, accept) for accept in (False, True))
    print('Complete preparations from arbitrary raw starts:', preset_cases)
    print('Overflow bridges and full raw saturation from varied pads:', entry_cases)
    print('Full blocks of direct guarded ramps including sentinel:', ramp_blocks)
