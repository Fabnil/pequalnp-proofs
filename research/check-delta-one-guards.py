#!/usr/bin/env python3
"""Check the delta-one guards by direct raw-state simulation."""

from random import Random


def parity(x):
    return bin(x).count("1") % 2


def run(state, start, stop, signs, clock, control_tap, taps, w):
    mask = (1 << w) - 1
    for t in range(start, stop):
        control, queue = state
        sign = signs[t]
        if queue >> (w - 1) == sign:
            upper = queue & (mask >> 1)
        else:
            upper = control * (mask >> 1)
            control = 1 - sign
        bit = clock[t] ^ (control_tap & control) ^ parity(taps & upper)
        state = control, 2 * upper + bit
    return state


def singleton_representatives(e, clock, control_tap, taps, m):
    w = m - 1
    mask = (1 << w) - 1
    f = 1 - e
    signs = [e] * m
    first_uniform_append = clock[0] ^ (control_tap & e) ^ (parity(taps) & e)
    candidates = [
        (f, f * mask),  # lock
        (e, e * mask ^ (1 << (w - 2))),  # first error at head one
        (e, e * mask ^ (1 << (w - 3))),  # first error at head two
    ]
    if first_uniform_append == e:
        candidates.append((e, e * mask))
    representatives = [
        run(state, 0, m, signs, clock, control_tap, taps, w)
        for state in candidates
    ]
    return representatives, first_uniform_append == e


def check_strict(e, clock, taps, m):
    w = m - 1
    points, d0 = singleton_representatives(e, clock, 0, taps, m)
    f = 1 - e
    signs = [e] * m + [f] * m + [e]
    image = {run(state, m, 2 * m + 1, signs, clock, 0, taps, w) for state in points}
    d1 = clock[m] ^ (parity(taps) & f) == f
    if len(image) >= 3 and not (d0 and d1):
        assert (clock[1] ^ clock[0]) == d0
        assert (clock[m + 1] ^ clock[m]) == d1
        return True
    return False


def check_double(e, clock, control_tap, taps, m):
    w = m - 1
    points, _ = singleton_representatives(e, clock, control_tap, taps, m)
    f = 1 - e
    signs = [e] * m + [f] * (2 * m)
    if w <= 7:
        # Reconstruct the genuine preceding image exhaustively at small width.
        raw = [run((control, queue), 0, m, signs, clock, control_tap, taps, w)
               for control in range(2) for queue in range(1 << w)]
    else:
        raw = points
    image = {run(state, m, 3 * m, signs, clock, control_tap, taps, w) for state in raw}
    assert len(image) <= 3
    if len(image) < 3:
        return "none"
    uniform = f ^ (control_tap & e) ^ (parity(taps) & f)
    assert clock[m + w] == uniform
    early = all(clock[t] == uniform for t in range(m + m // 2, 2 * m))
    # The second representative is old E, starting from layer one.
    old_e_prefix = points[1][1] >> (w - m // 2)
    assert early or old_e_prefix == f * ((1 << (m // 2)) - 1)
    return "early" if early else "late"


def main():
    rng = Random(120126)
    for m in (8, 16, 32):
        w = m - 1
        checked = 0
        for _ in range(4000):
            e = rng.randrange(2)
            clock = [rng.randrange(2) for _ in range(2 * m + 1)]
            checked += check_strict(e, clock, rng.getrandbits(w - 1), m)

        # Injective double from a trial at slot zero.
        early = [0] * (m - 1) + [1] + [1] * (2 * m)
        assert check_double(0, early, 0, 0, m) == "early"
        # Injective double whose only surviving early-class trial starts late.
        late = [0] * (3 * m)
        late[m - 2] = 1
        for slot in range(m - 3, 2 * m):
            late[m + slot] = int(slot != m + 1)
        assert check_double(0, late, 1, 0, m) == "late"
        print(f"M={m}: {checked} relevant strict rank-three bridges; early and late double guards checked")


if __name__ == "__main__":
    main()
