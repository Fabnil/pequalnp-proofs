"""Check the short-gap jump and sparse candidate search against exact inverses."""

from itertools import combinations
from random import Random


def inverse(z, s, control, fresh):
    width = 1 << s
    if z in (0, 2 * width):
        return z
    if z == width:
        return control * width + width // 2
    high, low = divmod(z, width)
    return high * width + control * (width // 2) + (low + 1 - fresh) // 2


def maximal_runs(values):
    starts = [0]
    starts.extend(i for i in range(1, len(values)) if values[i - 1] != values[i])
    starts.append(len(values))
    return list(zip(starts, starts[1:]))


def advance(z, s, control, refresh, low, high):
    for t in range(high - 1, low - 1, -1):
        z = inverse(z, s, control[t], refresh[t - 1])
    return z


def bit_word(control, start, s):
    word = 0
    for t in range(start, start + s):
        word = 2 * word + control[t]
    return word


def aligned_blocks(low, high):
    while low < high:
        largest = 1 << ((high - low).bit_length() - 1)
        if low:
            largest = min(largest, low & -low)
        yield low, largest
        low += largest


def sparse_addresses(low, high, giant, period):
    """Candidate addresses for a smallest discrepancy in a periodic residue."""
    if low == high:
        return []
    candidates = set()
    for block in range(low // giant, (high - 1) // giant + 1):
        origin = block * giant
        for residue in range(period):
            first = max(0, (low - origin - residue + period - 1) // period)
            end = min(giant // period, (high - origin - residue + period - 1) // period)
            for start, width in aligned_blocks(first, end):
                offsets = [1 << bit for bit in range(width.bit_length() - 1)]
                sparse = [0, *offsets]
                sparse.extend(x | y for x, y in combinations(offsets, 2))
                candidates.update(origin + residue + period * (start + d) for d in sparse)
    return sorted(candidates)


def verify_interval(s, p, d, control, refresh, old_run, new_run):
    width = 1 << s
    old_low, old_high = old_run
    new_low, new_high = new_run
    sign = control[old_low]
    near = width - 1 if sign else 1
    source = (0, near, width, width + near, 2 * width)
    gap_low, gap_high = new_high, old_low
    # Start at the preceding checkpoint and process its tail.
    after_tail = [advance(z, s, control, refresh, old_low, old_high - s) for z in source]
    if gap_high - gap_low <= s + 1:
        return False
    warm_end = gap_high - (s + 1)
    after_warm = [advance(z, s, control, refresh, warm_end, gap_high) for z in after_tail]
    clock_low, clock_high = gap_low - 1, warm_end - 1
    gap_phase = control[gap_low] ^ ((gap_low >> p) & 1)
    period = 1 << (p + 1)
    giant = period << d

    def mismatch(x):
        expected = gap_phase ^ (((x + 1 + s) >> p) & 1)
        assert expected == control[x + 1 + s]
        return refresh[x] != expected

    expected = next((x for x in range(clock_low, clock_high) if mismatch(x)), None)
    got = next((x for x in sparse_addresses(clock_low, clock_high, giant, period)
                if mismatch(x)), None)
    assert expected == got
    predicted = []
    for z in after_warm:
        if z in (0, 2 * width):
            predicted.append(z)
            continue
        assert z != width
        high, low = divmod(z, width)
        carry = low - bit_word(control, warm_end, s)
        assert carry in (0, 1)
        if got is not None:
            carry = 1 - refresh[got]
        predicted.append(high * width + bit_word(control, gap_low, s) + carry)
    expected_end = [advance(z, s, control, refresh, gap_low, gap_high) for z in after_tail]
    assert predicted == expected_end
    predicted_macro = [advance(z, s, control, refresh, new_high - s, new_high)
                       for z in predicted]
    actual_macro = [advance(z, s, control, refresh, new_high - s, old_high - s)
                    for z in source]
    assert predicted_macro == actual_macro
    return True


def verify_case(rng, q, p, d, s):
    full = 1 << q
    # B(t) = bit p, plus a higher affine C with first active bit p+1+d.
    least = p + d + 1
    b_mask = (1 << p) | (1 << least) | (rng.randrange(1 << (q - least - 1)) << (least + 1))
    b_shift = rng.randrange(2)
    controls = tuple(bin(b_mask & t).count("1") % 2 ^ b_shift for t in range(full))
    choices = [0, *(1 << i for i in range(q))]
    choices.extend((1 << i) | (1 << j) for i, j in combinations(range(q), 2))
    terms = [mask for mask in choices if rng.randrange(2)]
    refresh = tuple(sum((t & term) == term for term in terms) % 2 for t in range(full))
    runs = [(low, high) for low, high in maximal_runs(controls)
            if low > 0 and high < full and high - low >= s]
    tested = 0
    for new_run, old_run in zip(runs, runs[1:]):
        tested += verify_interval(s, p, d, controls, refresh, old_run, new_run)
    return tested


if __name__ == "__main__":
    rng = Random(55001)
    count = 0
    for p in range(1, 4):
        for d in range(1, 4):
            q = p + d + 5
            for _ in range(5):
                s = rng.randint((1 << p) + 1, 1 << (p + 1))
                count += verify_case(rng, q, p, d, s)
    print(f"Verified {count} variable long-gap jumps and exact sparse mismatch candidates.")
