"""Replay the numerical packet, complete raw order, and degree-bearing rows."""


def raw_parameters(p):
    return 1 << (p - 1), 1 << (2 * p + 1)


def fused(p, work):
    m, _ = raw_parameters(p)
    word, residue = divmod(work, 2 * m)
    carry, tail = divmod(residue, m)
    digit = word & 1
    low = (m // 2) * (digit ^ carry) + (1 - carry) * (tail // 2)
    return 2 * m * (word // 2) + m * (digit & carry) + low


def right(p, work):
    m, _ = raw_parameters(p)
    word, residue = divmod(work, 2 * m)
    carry, tail = divmod(residue, m)
    if word < 2 * m:
        return fused(p, work)
    low = (m // 2) * carry + (1 - carry) * (tail // 2)
    return 2 * m * (word - m) + m * ((word & 1) | carry) + low


def update(p, state, phase, fresh):
    _, width = raw_parameters(p)
    next_work = right(p, state // 2) if phase else min(state, width - 1)
    return 2 * next_work + fresh


def verify_order(p):
    _, width = raw_parameters(p)
    for phase in (0, 1):
        for fresh in (0, 1):
            previous = 0
            for state in range(2 * width):
                current = update(p, state, phase, fresh)
                assert previous <= current < 2 * width, (p, state, phase, fresh)
                previous = current


def verify_degree(p):
    _, width = raw_parameters(p)
    raw_width = 2 * width
    coefficient = []
    for mask in range(16 * raw_width):
        state = mask % raw_width
        phase, clock = (mask // raw_width) & 1, mask // (2 * raw_width)
        coefficient.append(update(p, state, phase, int(clock == 7)))
    for bit in range((len(coefficient) - 1).bit_length()):
        tap = 1 << bit
        for mask in range(len(coefficient)):
            if mask & tap:
                coefficient[mask] ^= coefficient[mask ^ tap]
    assert all(value == 0 for mask, value in enumerate(coefficient) if bin(mask).count("1") > 3)


def verify_packets(p):
    m, _ = raw_parameters(p)
    checked = 0
    for residue in range(m):
        for tape in range(1 << p):
            first = tape & 1
            increment = (residue & 1) | first
            if residue + increment >= m:
                continue
            state = 2 * (2 * m + residue) + first
            for slot in range(2 * p):
                fresh = (tape >> (slot + 1)) & 1
                state = update(p, state, int(slot >= p), fresh)
            assert state // 2 == 2 * m + residue + increment, (p, residue, tape)
            checked += 1
    return checked


def verify_delayed_pairs(p, colours):
    m, _ = raw_parameters(p)
    assert colours[-1] == 0 and 2 * sum(colours) < m
    state = 4 * m
    for colour in colours:
        for _ in range(2):
            for slot in range(2 * p):
                state = update(p, state, int(slot >= p), colour)
    assert state == 2 * (2 * m + 2 * sum(colours))


if __name__ == "__main__":
    for p in (2, 4, 8):
        verify_order(p)
        if p <= 4:
            verify_degree(p)
        packet_count = verify_packets(p)
        print(f"p={p}: full raw order, {packet_count} exact blocks")
    for colours in ([0], [1, 0], [1, 1, 0, 1, 0], [0, 1, 0, 0, 1, 0]):
        verify_delayed_pairs(8, colours)
    print("joint cubic ANF at p=2,4 and the delayed scratch count verified")
