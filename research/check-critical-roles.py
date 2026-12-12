#!/usr/bin/env python3
"""Sample exact critical-role and seam identities on raw ordered states."""

from random import Random


def replay(m, cases):
    rng = Random(731267 + m)
    n = 8  # strict runs per plateau
    mask = (1 << m) - 1
    strict_checks = seam_checks = aliases = injective_doubles = 0
    for _ in range(cases):
        taps = rng.getrandbits(m)
        ctl_tap = rng.getrandbits(1)
        phases = [rng.getrandbits(1), rng.getrandbits(1), rng.getrandbits(1)]
        offsets = [rng.getrandbits(1) for _ in range(3 * n * m)]

        def parity(x):
            return bin(x).count("1") % 2

        def sign(k):
            return phases[k // n] ^ (k % 2)

        def decorate(c, y, t):
            return c, y, offsets[t] ^ (ctl_tap & c) ^ parity(taps & y)

        def letter(state, t):
            c, y, low = state
            s = sign(t // m)
            if (y >> (m - 1)) == s:
                return decorate(c, ((2 * y) | low) & mask, t)
            return decorate(1 - s, c * mask, t)

        def run(state, start, stop):
            for t in range(start, stop):
                state = letter(state, t)
            return state

        def uniform(c, s, k):
            return decorate(c, s * mask, k * m - 1)

        def roles(k):
            e = sign(k)
            f = e ^ 1
            assert sign(k - 1) == f and sign(k - 2) == e
            result = [None] * 3
            result[2 * e] = run(uniform(e, e, k - 2), (k - 2) * m, k * m + 1)
            result[2 * f] = run(uniform(f, f, k - 1), (k - 1) * m, k * m + 1)
            result[1] = run(uniform(f, e, k - 1), (k - 1) * m, k * m + 1)
            assert result == sorted(result)
            return result

        for h in (1, 2):
            for k in range(h * n + 3, h * n + n - 2):
                e = sign(k)
                f = e ^ 1
                source = roles(k)
                receiver = roles(k + 1)
                a = run(uniform(e, e, k - 2), (k - 2) * m, (k - 1) * m)[1] == f * mask
                d = run(uniform(e, f, k - 1), (k - 1) * m, k * m)[1] == e * mask
                expected = receiver[:]
                if a and not d:
                    expected[2 * e] = receiver[1]
                actual = [run(state, k * m + 1, (k + 1) * m + 1) for state in source]
                assert actual == expected
                aliases += len(set(source)) != 3
                strict_checks += 1

        for h in (0, 1):
            start = h * n + n - 2
            stop = (h + 1) * n + 3
            image = [run(state, start * m + 1, stop * m + 1) for state in roles(start)]
            receiver = roles(stop)
            table = [receiver.index(point) for point in image]
            assert table == sorted(table)
            if len(set(table)) == 3 and phases[h] != phases[h + 1]:
                f = phases[h + 1]
                double_start = ((h + 1) * n - 1) * m
                guard = f ^ (ctl_tap & f) ^ (parity(taps) & f)
                assert all(offsets[t] == guard for t in range(double_start - 1, double_start + m - 1))
                injective_doubles += 1
            seam_checks += 1
    print(f"M={m}: {strict_checks} strict bridges, {aliases} aliased inputs, "
          f"{seam_checks} seam bridges, {injective_doubles} injective doubled seams")


if __name__ == "__main__":
    for length in (2, 4, 8):
        replay(length, 1000)
