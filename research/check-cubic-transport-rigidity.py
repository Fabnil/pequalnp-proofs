"""Exhaustively check the two transport obstructions on small projections."""

from itertools import combinations_with_replacement, product


def coefficients(values, bits):
    result = list(values)
    for bit in range(bits):
        step = 1 << bit
        for start in range(0, len(result), 2 * step):
            for point in range(start + step, start + 2 * step):
                result[point] ^= result[point - step]
    return result


def is_weight_at_least(mask, count):
    return bin(mask).count("1") >= count


def passive_projections(n, k):
    size, cap = 1 << n, 1 << k
    high, bit = size // 2, 1 << (n - k - 1)
    count = 0
    for values in combinations_with_replacement(range(cap), size):
        if values[high - 1] == 0:
            continue
        if any(values[x] != values[x | bit] for x in range(high) if x & bit == 0):
            continue
        coef = coefficients(values, n)
        if any(v and is_weight_at_least(a, 3) for a, v in enumerate(coef)):
            continue
        assert coef[high | bit] == 0
        count += 1
    return count


def fused_template(x, middle_bits, sign_high, sign_hole, rounding):
    h = x >> (middle_bits + 2)
    middle = (x >> 2) & ((1 << middle_bits) - 1)
    b, y = (x >> 1) & 1, x & 1
    if h != sign_high:
        return h * ((1 << (middle_bits + 1)) - 1)
    if b == sign_hole:
        return 2 * middle + y
    cross = rounding & ((middle & 1) == sign_hole)
    middle += (1 - 2 * sign_hole) * cross
    return 2 * middle + (1 ^ sign_hole ^ cross)


def fused_projections():
    # Raw order (h, U, b, y), with one middle high bit U. Output is (G, F_k).
    n = 4
    high, hole, data = 8, 2, 1
    corner_monomial = high | hole | data
    forms = set()
    for values in combinations_with_replacement(range(4), 1 << n):
        coef = coefficients(values, n)
        if coef[-1] or (coef[corner_monomial] & 1) == 0:
            continue
        if any(
            v & 1 and a & data and is_weight_at_least(a, 3) and a != corner_monomial
            for a, v in enumerate(coef)
        ):
            continue
        active = []
        for h, b in product((0, 1), repeat=2):
            for mid in (0, 1):
                x = high * h + 4 * mid + hole * b
                assert values[x] // 2 == values[x + 1] // 2
                if (values[x] ^ values[x + 1]) & 1:
                    active.append((h, mid, b))
        assert len(active) == 2
        h_star, _, b_star = active[0]
        assert set(active) == {(h_star, 0, b_star), (h_star, 1, b_star)}
        for h, mid, b, y in product((0, 1), repeat=4):
            x = high * h + 4 * mid + hole * b + y
            g = values[x] // 2
            if h != h_star:
                assert g == h
            elif b == b_star:
                assert g == mid and values[x] % 2 == y
            elif b_star == 0:
                assert mid <= g <= mid + 1
            else:
                assert mid - 1 <= g <= mid
        forms.add(values)
    expected = {
        tuple(fused_template(x, 1, h, b, rounding) for x in range(16))
        for h, b, rounding in product((0, 1), repeat=3)
    }
    assert forms == expected and len(forms) == 8
    return len(forms)


def check_templates():
    tables = 0
    for middle_bits in (1, 2, 4, 7, 9):
        state_bits = middle_bits + 3
        for rounding in (0, 1):
            values = []
            for sign_high, sign_hole in product((0, 1), repeat=2):
                table = [
                    fused_template(x, middle_bits, sign_high, sign_hole, rounding)
                    for x in range(1 << state_bits)
                ]
                assert table == sorted(table)
                values.extend(table)
                tables += 1
            coef = coefficients(values, state_bits + 2)
            assert not any(v and is_weight_at_least(a, 4) for a, v in enumerate(coef))
    return tables


if __name__ == "__main__":
    for n, k in ((3, 2), (4, 3), (5, 2)):
        print(f"Passive quadratic projections {n}→{k} bits: {passive_projections(n, k)}")
    print("Cubic fused projections on four input bits, all four active corners:", fused_projections())
    print("Global order and joint degree on template tables at several widths:", check_templates())
