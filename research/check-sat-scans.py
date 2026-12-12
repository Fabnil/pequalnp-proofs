from itertools import product


def parity(value):
    return bin(value).count("1") % 2


def cubic_step(state, down, commit, scan, mismatch):
    accept, valid, scratch = state
    direction = 1 ^ down
    gate = (valid & scratch) ^ ((direction ^ scan) & (valid ^ scratch))
    emitted = (accept & valid) ^ (direction & (accept ^ valid))
    return (
        emitted if commit else accept,
        down if commit else gate,
        direction ^ mismatch,
    )


def quartic_step(state, finalize, down, commit, scan, mismatch):
    forbidden, accept, valid, scratch = state
    if not commit:
        new_valid = (
            (valid & scratch) ^ (down & (valid ^ scratch)) if scan else 1 ^ down
        )
        return forbidden, accept, new_valid, mismatch ^ (1 ^ down)
    if finalize:
        return forbidden | accept, 0, down, mismatch ^ (1 ^ down)
    new_accept = (accept | valid) if not down else (accept & valid)
    return forbidden, new_accept, down, mismatch ^ (1 ^ down)


def cubic_scan(state, residuals, down):
    for residual in residuals:
        for commit, scan in product(range(2), repeat=2):
            for r0, r1, r2 in product(range(2), repeat=3):
                mismatch = parity(residual & ((r1 ^ r0) + 2 * (r2 ^ r0)))
                state = cubic_step(state, down, commit, scan, mismatch)
    return state


def quartic_scan(state, residuals, finalize, down):
    for residual in residuals:
        for commit, scan in product(range(2), repeat=2):
            for challenge in range(4):
                mismatch = parity(residual & (challenge ^ 3))
                state = quartic_step(state, finalize, down, commit, scan, mismatch)
    return state


def quartic_suffix(state, rows):
    for index, residuals in enumerate(rows):
        if index != 0:
            state = quartic_scan(state, residuals, 0, 0)
        state = quartic_scan(state, residuals, 0, 1)
        state = quartic_scan(state, residuals, 1, 0)
        state = quartic_scan(state, residuals, 1, 1)
    return state


for residuals in product(range(4), repeat=2):
    exists = 0 in residuals
    probe = (1, 0, 1)
    after_up = cubic_scan((0, 0, 0), residuals, 0)
    assert (after_up == probe) == exists
    assert cubic_scan(after_up, residuals, 1)[0] == 0
    assert cubic_scan(probe, residuals, 1)[0] == (not exists)
print("Cubic: 16 residual tables, each start safe and both probe outcomes verified")

for a, b, c, d in product(range(4), repeat=4):
    rows = [(a, b), (c, d)]
    state = (0, 0, 0, 0)
    for index, residuals in enumerate(rows):
        exists = 0 in residuals
        probe = (0, 1, 0, 1)
        at_probe = quartic_scan(state, residuals, 0, 0)
        assert (at_probe == probe) == exists
        assert (quartic_suffix(probe, rows[index:])[0] == 0) == exists
        for finalize, down in ((0, 1), (1, 0), (1, 1)):
            at_probe = quartic_scan(at_probe, residuals, finalize, down)
        state = at_probe
        assert state[:2] == (0, 0)
print("Quartic: 256 shared two-input words, each start safe and both probes verified")
