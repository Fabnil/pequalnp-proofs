"""Repack the indexed transition hints with smaller lanes and row offsets."""

import argparse
from pathlib import Path
import re

from reduce_indexed_certificate import ROOT, NUMERAL, column, digits, pack, variable_values


def leaf_index(blocks, lo, hi):
    values = blocks[lo:hi]
    if len(values) == 1 or all(x == values[0] for x in values):
        return values[0]
    mid = lo + (hi - lo) // 2
    return f"(if block < {mid} then {leaf_index(blocks, lo, mid)} else {leaf_index(blocks, mid, hi)})"


def tile_moves(name, rows, per_block, bits, choices, stride):
    blocks = []
    peak_payload = 0
    max_directory = 0
    for start in range(0, len(rows), per_block):
        offsets = [0]
        active = []
        for row in rows[start:start + per_block]:
            active.extend(row)
            offsets.append(len(active))
        width = offsets[-1].bit_length()
        assert width < 16
        header = (pack(offsets, width) << 4) + width
        payload = pack(active, bits)
        peak_payload = max(peak_payload, payload.bit_length())
        max_directory = max(max_directory, header.bit_length())
        blocks.append(f"({header:#x}, {payload:#x})")
    table = leaf_index(blocks, 0, len(blocks))
    arg = "block" if table.startswith("(if ") else "_block"
    text = (f"private def {name}Blocks ({arg} : Nat) : Nat × Nat :=\n  {table}\n"
            f"private def {name} (i : Nat) : Nat := readMoveBlock {name}Blocks "
            f"{per_block} {bits} {choices} {stride} i\n")
    return text, peak_payload, max_directory


def parse_index(table):
    tokens = iter(re.findall(rf"{NUMERAL}|\d+|if|block|then|else|<|\(|\)|,", table))

    def read():
        assert next(tokens) == "("
        t = next(tokens)
        if t == "if":
            assert next(tokens) == "block"
            assert next(tokens) == "<"
            bound = int(next(tokens))
            assert next(tokens) == "then"
            left = read()
            assert next(tokens) == "else"
            right = read()
            item = (bound, left, right)
        else:
            assert next(tokens) == ","
            item = (int(t, 16), int(next(tokens), 16))
        assert next(tokens) == ")"
        return item

    result = read()
    assert next(tokens, None) is None
    return result


def at_block(table, index):
    if len(table) == 2:
        return table
    bound, left, right = table
    return at_block(left if index < bound else right, index)


def decode_text(text, name, count):
    if "Blocks" not in text:
        assert text == f"private def {name} (_i : Nat) : Nat := 0\n"
        return [0] * count
    match = re.fullmatch(rf"private def {name}Blocks \(_?block : Nat\) : Nat × Nat :=\n  (.*)\n"
                         rf"private def {name} \(i : Nat\) : Nat := readMoveBlock {name}Blocks "
                         r"(\d+) (\d+) (\d+) (\d+) i\n", text)
    table = parse_index(match[1])
    rows, bits, choices, stride = map(int, match.groups()[1:])
    result = []
    for index in range(count):
        tile, slot = divmod(index, rows)
        header, payload = at_block(table, tile)
        width = header & 15
        offsets = header >> 4

        def offset(k):
            return (offsets >> (width * k)) & ((1 << width) - 1)

        start, end = offset(slot), offset(slot + 1)
        assert end >= start
        code = (payload >> (start * bits)) & ((1 << (bits * (end - start))) - 1)
        lanes = [(code >> (bits * i)) & ((1 << bits) - 1) for i in range(end - start)]
        if choices:
            lanes = [(a // choices) * stride + a % choices + 1 for a in lanes]
        result.append(pack(lanes, 16))
    return result


def encode_column(name, values, previous_count, stride, permutation_count, tight, max_block):
    rows = [list(digits(value, 16)) for value in values]
    if not any(rows):
        return f"private def {name} (_i : Nat) : Nat := 0\n", "empty"
    assert previous_count > 0
    for row in rows:
        for entry in row:
            dest, perm = divmod(entry - 1, stride)
            assert 0 <= dest < previous_count and 0 <= perm < permutation_count

    modes = [(rows, 16, 0)]
    if tight:
        direct_bits = (stride * (previous_count - 1) + permutation_count).bit_length()
        modes.append((rows, direct_bits, 0))
        dense_bits = (previous_count * permutation_count - 1).bit_length()
        if dense_bits < direct_bits:
            dense = [[((entry - 1) // stride) * permutation_count + (entry - 1) % stride for entry in row]
                     for row in rows]
            modes.append((dense, dense_bits, permutation_count))

    attempts = []
    for lanes, bits, count in modes:
        assert all(0 <= v < (1 << bits) for row in lanes for v in row)
        for rows_per_block in (8, 16, 24, 32, 48, 64, 96, 128):
            if rows_per_block > max_block:
                continue
            text, peak, directory = tile_moves(name, lanes, rows_per_block, bits, count, stride)
            if peak > 16384:
                continue
            note = f"{rows_per_block}-row blocks, {bits}-bit lanes, {'dense' if count else 'direct'}, "
            note += f"largest payload {peak} bits, directory {directory} bits"
            attempts.append((len(text), bits != 16 or count > 0, rows_per_block, text, note))
    _, _, _, text, note = min(attempts)
    return text, note


def render_moves(pin, source, tight, max_block):
    widths = {int(f): int(n) for f, n in re.findall(r"^def level([3-8]) : IndexedLayer := ⟨(\d+),", source, re.M)}
    stride, permutation_count = (32, 24) if pin == 0 else (8, 6)
    before_bytes = after_bytes = hints = 0
    for fuel, size in widths.items():
        name = f"f{fuel}Moves"
        previous_count = widths.get(fuel - 1, 0)
        values = variable_values(source, name, size)
        old = column(source, name, "readVariable")
        text, note = encode_column(name, values, previous_count, stride, permutation_count, tight, max_block)
        assert decode_text(text, name, size) == values
        print(f"pin{pin} fuel {fuel}: {len(old[0])} -> {len(text)} bytes; {note}")
        before_bytes += len(old[0])
        after_bytes += len(text)
        hints += sum(len(list(digits(v, 16))) for v in values)
        source = source[:old.start()] + text + source[old.end():]
    print(f"pin{pin}: round-tripped all {hints} indexed hints; move columns {before_bytes} -> {after_bytes} bytes.")
    return source


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pin", type=int, choices=[0, 2])
    parser.add_argument("--max-block", type=int, default=64)
    parser.add_argument("--wide", action="store_true", help="Keep original 16-bit lanes")
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    if args.max_block < 8:
        raise ValueError("A move block must hold at least eight rows")
    original = (ROOT / f"ReducedIndexedPin{args.pin}Data.inc").read_text()
    packed = render_moves(args.pin, original, not args.wide, args.max_block)
    args.out.write_text(packed)
    print(f"Total source {len(original.encode())} -> {len(packed.encode())} bytes.")
