from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from random import Random


HERE = Path(__file__).resolve().parent
RESET = HERE / 'check-cubic-live-reset.py'
if not RESET.exists():
    RESET = HERE.parent / 'cubic-rank-comparator' / RESET.name
spec = spec_from_file_location('live_reset', RESET)
base = module_from_spec(spec)
spec.loader.exec_module(base)


def candidate(clock, accept):
    """Two traces, one challenge, four stages and four sign subslots."""
    factor, local = divmod(clock, 64)
    values = [(local >> i) & 1 for i in range(5, -1, -1)]
    proposed_trace, stage_high, stage_low, challenge, subclock, sign = values
    direction = int(factor != 0)
    enabled = accept if factor == 0 else factor == 1
    error = proposed_trace if enabled else 1
    q = challenge & error
    guard = q ^ stage_low ^ (subclock & (1 ^ stage_high))

    def tests(u):
        x, flag = divmod(u, 2)
        return [stage_low & (1 ^ stage_high),
                1 ^ sign ^ (stage_high & (1 ^ stage_low)) ^ direction,
                flag ^ direction ^ stage_high,
                stage_low & (x & 1),
                stage_low & ((x >> 1) & 1)]

    return 1 ^ sign ^ guard, tests


def run_right(d, state, sign, b, bottom, tests):
    for slot in range(d.P):
        old = state[0]
        state = d.right(old, slot, sign, 1 ^ b, bottom, 0)
        _, rails = state
        u = (old % d.m) // 2
        errors = tests(u)
        for j in range(d.D - 1):
            i = 3*d.D + 1 + j
            rails[i] = sign ^ d.rho(d.e + 1 - i) ^ (errors[j] if j < len(errors) else 0)
    return state


def run_left(d, state, reflect, bottom):
    for _ in range(d.P):
        state = d.left(*state, reflect, bottom)
    return state


def rotated_image(d, start, accept):
    j_length = 256
    state = start
    for j in range(4*j_length):
        a, b = (j // (2*j_length)) & 1, (j // j_length) & 1
        sign = (j & 1) ^ a ^ b
        if a and b:
            bottom, tests = candidate(j - 3*j_length, accept)
        else:
            bottom, tests = (j >> 2) & 1, lambda u: [u & 1]
        state = run_right(d, state, sign, b, bottom, tests)
        if j == 2*j_length:
            assert state[0] == d.m//2 - 1
        if j == 2*j_length + 1:
            assert state[0] == d.m
        if j == 3*j_length - 1:
            assert state[0] == d.m and state[1][:3] == [1, 0, 1]
        if j == 3*j_length:
            assert state[0] == d.m + d.K//2 + 1
        if j == 4*j_length - 1:
            assert (state[0] >= d.m) == accept
        state = run_left(d, state, 1 ^ a, bottom)
    assert (state[0] >= d.N//2) == accept
    return state


def check_satellite(d, random):
    negative_outputs = []
    for _ in range(12):
        state = d.m-1, [random.randrange(2) for _ in range(d.q)]
        pos_bottom, neg_bottom = random.randrange(2), random.randrange(2)
        state = run_left(d, state, False, pos_bottom)
        state = run_right(d, state, 0, 1, pos_bottom, lambda u: [1, u & 1])
        assert state[0] == d.m
        state = run_left(d, state, False, neg_bottom)
        state = run_right(d, state, 1, 1, 0, lambda u: [u & 1, (u >> 1) & 1])
        assert state[0] == d.m - 1
        negative_outputs.append(state)
    assert all(output == negative_outputs[0] for output in negative_outputs)
    return len(negative_outputs)


if __name__ == '__main__':
    random = Random(203)
    satellite_count = sum(check_satellite(base.Decoder(d), random) for d in (4, 8, 16))
    print('Full negative orbit endpoints from independently varied scratch:', satellite_count)
    trajectories = 0
    for width in (8, 16):
        decoder = base.Decoder(width)
        for accept in (False, True):
            starts = [(0, [0] * decoder.q), (decoder.N - 1, [1] * decoder.q)]
            starts.append((random.randrange(decoder.N),
                           [random.randrange(2) for _ in range(decoder.q)]))
            images = [rotated_image(decoder, start, accept) for start in starts]
            assert all(image == images[0] for image in images)
            high = images[0][0] >= decoder.N//2
            image = {int(g or high) for g in (False, True)}
            assert image == ({1} if accept else {0, 1})
            trajectories += len(images)
    print('Full rotated trace-scan trajectories with terminal rank checked:', trajectories)
