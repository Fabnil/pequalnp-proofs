from itertools import product


sizes = (3, 1)
groups = len(sizes)
code_bits = 1 + (groups + 1).bit_length()
max_code = (1 << code_bits) - 1
tag = 1 << (code_bits - 1)
reset_code = groups + 1

carry_codes = []
boundaries = []
for group, size in enumerate(sizes, 1):
    for _ in range(size):
        carry_codes.extend((tag, group))
    helper = tag
    carry_codes.append(helper)
    for coordinate in range(code_bits - 1):
        helper ^= 1 << coordinate
        carry_codes.append(helper)
    boundaries.append(len(carry_codes))
    carry_codes.append(reset_code if group == 1 else tag)

length = len(carry_codes)
horizon = 1 << length
clipping = (horizon - 1) ^ sum(1 << bit for bit in boundaries)
profile_coefficients = [
    value ^ (carry_codes[index - 1] if index else 0)
    for index, value in enumerate(carry_codes)
]
linear_profile = [0] * horizon
for slot in range(1, horizon):
    low_bit = slot & -slot
    linear_profile[slot] = (
        linear_profile[slot ^ low_bit]
        ^ profile_coefficients[low_bit.bit_length() - 1]
    )
profile = [value ^ linear_profile[clipping] ^ max_code for value in linear_profile]
pieces = [
    max([group for group, bit in enumerate(boundaries, 1) if (slot >> bit) & 1] or [0])
    for slot in range(horizon)
]
fixed_parity = [(1 + groups - group) % 2 for group in range(groups + 1)]
band_size = 2 * (max_code + 1)
winner = max_code + 1 + band_size * (groups + 1)


def live_code(group, code, mark):
    return (
        max_code + 1 + (groups - group) * band_size
        + 2 * (max_code - code) + (mark ^ fixed_parity[group])
    )


def update(state, group, code, mark):
    if state == winner:
        return winner
    reset_slot = group == 1 and code == (max_code ^ reset_code)
    if state <= max_code:
        if reset_slot and state == max_code:
            return live_code(group, code, mark)
        return code
    test_slot = group and code == (max_code ^ group) and mark == (fixed_parity[group] ^ 1)
    if test_slot and state <= live_code(group, max_code, fixed_parity[group]):
        return code
    return live_code(group, code, mark)


table_count = 0
for group, code, mark in product(range(groups + 1), range(max_code + 1), range(2)):
    values = [update(state, group, code, mark) for state in range(winner + 1)]
    assert len(set(values)) <= 3 and values == sorted(values)
    table_count += 1

parameter_count = 0
start_states = (0, max_code, live_code(0, 0, 0), winner)
for chi in product(range(2), repeat=2):
    selector_bits = ((0, chi[0], chi[1], 1), (0, 1))
    coefficients = []
    for bits in selector_bits:
        for index in range(1, len(bits)):
            coefficients.extend((bits[index] ^ bits[index - 1], 0))
        coefficients.extend([0] * code_bits + [1])
    clock_mask = sum(value << index for index, value in enumerate(coefficients))
    valid = all(bits == tuple(sorted(bits)) for bits in selector_bits)
    for start in start_states:
        state = start
        for slot in range(horizon):
            mark = bin(slot & clock_mask).count("1") % 2
            state = update(state, pieces[slot], profile[slot], mark)
        assert (state > max_code) == (start == winner or valid), (selector_bits, start, state)
    parameter_count += 1

print(f"{table_count} scan tables are ordered and have rank at most three")
print(f"Full-scan endpoints agree for {len(start_states)} starts in all {parameter_count} parameter cases")
