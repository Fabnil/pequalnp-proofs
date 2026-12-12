#!/usr/bin/env python3
from itertools import product


def unpack(value, width):
    size = 1 << width
    return (value >> (width + 1)) & 1, (value >> width) & 1, value % size


def pack(head, partner, payload, width):
    return ((2 * head + partner) << width) + payload


def right(payload, incoming, width):
    return (incoming << (width - 1)) | (payload >> 1)


def left(payload, incoming, width):
    return ((payload << 1) | incoming) & ((1 << width) - 1)


def forward(value, bit, pad, width):
    head, partner, payload = unpack(value, width)
    live = head ^ partner
    payload_head = payload >> (width - 1)
    matched = live & (1 ^ head ^ bit)
    fixed = (1 ^ live) & (1 ^ head ^ bit)
    next_head = head ^ (matched & (head ^ payload_head))
    baseline = right(payload, head ^ live, width)
    next_payload = (
        baseline
        ^ (matched * (baseline ^ left(payload, pad, width)))
        ^ (fixed * (baseline ^ payload))
    )
    return pack(next_head, next_head ^ matched, next_payload, width)


def backward(value, bit, pad, width):
    head, partner, payload = unpack(value, width)
    live = head ^ partner
    payload_head = payload >> (width - 1)
    shifted = (1 ^ live) & (head ^ bit)
    released = shifted & (payload_head ^ head)
    old_head = head ^ (live & (head ^ bit))
    old_payload = (
        payload
        ^ (live * (payload ^ right(payload, head, width)))
        ^ (shifted * (payload ^ left(payload, pad, width)))
    )
    return pack(old_head, old_head ^ live ^ released, old_payload, width)


def transfer(value, pad, width):
    head, partner, payload = unpack(value, width)
    live = head ^ partner
    endpoint = 1 ^ pad
    extreme = pad * ((1 << width) - 1)
    return pack(
        head ^ (live & (head ^ endpoint)),
        partner ^ (live & (partner ^ endpoint)),
        payload ^ (live * (payload ^ extreme)),
        width,
    )


def forward_numeric(value, bit, pad, h):
    if bit == 0:
        if value < 2 * h:
            return value
        if value < 3 * h:
            return 2 * h + 2 * (value - 2 * h) + pad
        if value < 4 * h:
            return 4 * h + 2 * (value - 3 * h) + pad
        if value < 6 * h:
            return 6 * h + (value - 4 * h) // 2
        return 7 * h + (value - 6 * h) // 2
    if value < 2 * h:
        return value // 2
    if value < 4 * h:
        return h + (value - 2 * h) // 2
    if value < 5 * h:
        return 2 * h + 2 * (value - 4 * h) + pad
    if value < 6 * h:
        return 4 * h + 2 * (value - 5 * h) + pad
    return value


def backward_numeric(value, bit, pad, h):
    if bit == 0:
        if value < 2 * h:
            return value
        if value < 4 * h:
            return 2 * h + (value - 2 * h) // 2
        if value < 6 * h:
            return 3 * h + (value - 4 * h) // 2
        if value < 7 * h:
            return 4 * h + 2 * (value - 6 * h) + pad
        return 6 * h + 2 * (value - 7 * h) + pad
    if value < h:
        return 2 * value + pad
    if value < 2 * h:
        return 2 * h + 2 * (value - h) + pad
    if value < 4 * h:
        return 4 * h + (value - 2 * h) // 2
    if value < 6 * h:
        return 5 * h + (value - 4 * h) // 2
    return value


def joint_degree(values):
    coefficients = list(values)
    for bit in range((len(coefficients) - 1).bit_length()):
        for index in range(len(coefficients)):
            if index & (1 << bit):
                coefficients[index] ^= coefficients[index ^ (1 << bit)]
    return max(bin(index).count("1") for index, value in enumerate(coefficients) if value)


def verify_letters():
    for width in range(1, 10):
        size = 1 << (width + 2)
        half_payload = 1 << (width - 1)
        forward_rows, backward_rows = [], []
        for pad, bit in product((0, 1), repeat=2):
            forward_row = [forward(state, bit, pad, width) for state in range(size)]
            backward_row = [backward(state, bit, pad, width) for state in range(size)]
            assert forward_row == sorted(forward_row)
            assert backward_row == sorted(backward_row)
            assert forward_row == [
                forward_numeric(state, bit, pad, half_payload) for state in range(size)
            ]
            assert backward_row == [
                backward_numeric(state, bit, pad, half_payload) for state in range(size)
            ]
            assert all(backward_row[forward_row[state]] == state for state in range(pad, size, 2))
            forward_rows.extend(forward_row)
            backward_rows.extend(backward_row)
        assert joint_degree(forward_rows) <= 3
        assert joint_degree(backward_rows) <= 3
        transfer_rows = []
        for pad in (0, 1):
            row = [transfer(state, pad, width) for state in range(size)]
            bound = 2 * half_payload - 1 if pad else 6 * half_payload
            assert row == sorted(row)
            assert row == [
                bound if 2 * half_payload <= state < 6 * half_payload else state
                for state in range(size)
            ]
            transfer_rows.extend(row)
        assert joint_degree(transfer_rows) <= 2


def encode(value, bits, pad):
    head = value >> (bits - 1)
    rest = (value % (1 << (bits - 1))) << (bits + 1)
    return pack(head, 1 ^ head, rest + pad * ((1 << (bits + 1)) - 1), 2 * bits)


def verify_macros():
    for bits in range(1, 8):
        width = 2 * bits
        for pad in (0, 1):
            for target in (range(1, 1 << bits) if pad else range((1 << bits) - 1)):
                neighbor = target - 1 if pad else target + 1
                target_bits = [(target >> i) & 1 for i in reversed(range(bits))]
                midpoint = {}
                for word in range(1 << bits):
                    state = encode(word, bits, pad)
                    for bit in target_bits:
                        state = forward(state, bit, pad, width)
                    midpoint[word] = state
                    head, partner, _ = unpack(state, width)
                    expected_band = 0 if word < target else 3 if word > target else None
                    assert (head ^ partner) == 1 if expected_band is None else (
                        2 * head + partner == expected_band
                    )
                assert transfer(midpoint[target], pad, width) == midpoint[neighbor]
                for word, state in midpoint.items():
                    state = transfer(state, pad, width)
                    for bit in reversed(target_bits):
                        state = backward(state, bit, pad, width)
                    state &= ~((1 << (bits + 1)) - 1)
                    assert state == encode(neighbor if word == target else word, bits, 0)


def verify_weight_divisibility():
    for bits in range(1, 5):
        size = 1 << bits
        for degree in range(1, 3):
            columns = [
                sum((monomial & value == monomial) << value for value in range(size))
                for monomial in range(size)
                if bin(monomial).count("1") <= degree
            ]
            modulus = 1 << ((bits + degree - 1) // degree - 1)
            for selection in product((0, 1), repeat=len(columns)):
                truth_table = 0
                for enabled, column in zip(selection, columns):
                    if enabled:
                        truth_table ^= column
                assert bin(truth_table).count("1") % modulus == 0


if __name__ == "__main__":
    verify_letters()
    print("Both comparison ANFs have degree at most 3, and transfer has degree at most 2.")
    print("Numerical formulas, full order and both inverses pass for payloads of 1-9 bits.")
    verify_macros()
    print("Every adjacent move in both directions passes on 1-7 logical bits.")
    verify_weight_divisibility()
    print("All affine and quadratic weight divisibility cases pass on 1-4 clock bits.")
