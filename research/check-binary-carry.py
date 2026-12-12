"""Finite replay of the full-chain primitives and periodic code arithmetic."""

from itertools import product


def cell(value, high_index, kind):
    pair_mask = (1 << (high_index + 1)) - 1
    tail_mask = (1 << (high_index - 1)) - 1
    u = (value >> high_index) & 1
    b = (value >> (high_index - 1)) & 1
    tail = value & tail_mask
    if kind == "carry":
        p, q, tail = u & b, u ^ b, tail if b == 0 else 0
    elif kind == "borrow":
        p, q, tail = u | b, 1 ^ u ^ b, tail if b == 1 else tail_mask
    elif kind == "copy0":
        p, q, tail = u | b, u, tail if u == 0 else 0
    elif kind == "copy1":
        p, q, tail = u & b, u, tail if u == 1 else tail_mask
    else:
        raise ValueError(kind)
    return (value & ~pair_mask) | (p << high_index) | (q << (high_index - 1)) | tail


def arithmetic(value, p, direction):
    top = (1 << (2 * p + 2)) - 1
    value = (value & ~1) | (direction == 1)
    for _ in range(p):
        value = min(2 * value, top)
    for _ in range(p):
        value = cell(value, p + 1, "carry" if direction == 1 else "borrow") // 2
    for _ in range(p):
        value = min(2 * cell(value, p, "copy0" if direction == 1 else "copy1"), top)
    for _ in range(p):
        value //= 2
    return value & ~1


def emit(value, p, direction):
    value = arithmetic(value, p, direction)
    value = (value & ~3) | (2 if direction == 1 else 0)
    return arithmetic(value, p, -direction)


def audit(p):
    size = 1 << (2 * p + 2)
    for i in (p, p + 1):
        for kind in ("carry", "borrow", "copy0", "copy1"):
            outputs = [cell(x, i, kind) for x in range(size)]
            assert outputs == sorted(outputs)
            assert all(0 <= y < size for y in outputs)

    checked_moves = 0
    for level, direction in product(range(1 << p), (-1, 1)):
        if 0 <= level + direction < (1 << p):
            assert arithmetic(2 * level, p, direction) == 2 * (level + direction)
            checked_moves += 1

    max_work = ((1 << p) - 3) // 2
    checked_probes = 0
    for work, direction, marker in product(range(max_work + 1), (-1, 1), (0, 1)):
        if work == 0 and direction == -1 and marker == 0:
            continue
        encoded = 4 * work + 2 * marker
        match = marker == (direction == 1)
        new_work = work + direction * match
        result = emit(encoded, p, direction)
        assert result // 4 == new_work
        assert emit(result, p, direction) == result
        assert (result & ~3) == 4 * new_work
        checked_probes += 1

    print(f"p={p}, physical_states={size}, arithmetic_cases={checked_moves}, guard_cases={checked_probes}")


if __name__ == "__main__":
    for width in (2, 4, 8):
        audit(width)
