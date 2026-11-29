"""Compress indexed L-meta-46868 data and replay every row independently."""

import argparse
from dataclasses import dataclass
from functools import lru_cache
from itertools import permutations
from pathlib import Path
import re


ROOT = Path(__file__).resolve().parent
NUMERAL = r"0x[0-9a-f]+"
WORD_MASK = (1 << 32) - 1
popcount = getattr(int, "bit_count", lambda a: bin(a).count("1"))


@dataclass
class Layer:
    keys: list
    cuts: list
    moves: list
    wires: list


def column(source, name, reader):
    pattern = (
        rf"^private def {name}Blocks [^\n]*\n(.*?)\n"
        rf"private def {name} \(i : Nat\) : Nat := {reader} {name}Blocks (\d+) i\n"
    )
    match = re.search(pattern, source, re.M | re.S)
    if match is None:
        raise ValueError(f"Column {name} is absent")
    return match


def fixed_values(source, name, count=None):
    match = column(source, name, "readPacked")
    bits = int(match[2]) * 4
    cells = [
        (int(block, 16) >> (bits * i)) & ((1 << bits) - 1)
        for block in re.findall(NUMERAL, match[1])
        for i in range(8)
    ]
    if count is None:
        while cells and cells[-1] == 0:
            cells.pop()
        return cells
    assert len(cells) == (count + 7) // 8 * 8
    return cells[:count]


def variable_values(source, name, count):
    match = column(source, name, "readVariable")
    bits = int(match[2]) * 4
    cells = []
    for head, body in re.findall(rf"\(({NUMERAL}), ({NUMERAL})\)", match[1]):
        offsets = [((int(head, 16) >> (bits * i)) & ((1 << bits) - 1)) * 4 for i in range(9)]
        for below, above in zip(offsets, offsets[1:]):
            if len(cells) == count:
                break
            assert above >= below
            cells.append((int(body, 16) >> below) & ((1 << (above - below)) - 1))
    assert len(cells) == count
    return cells


def parse(pin):
    source = (ROOT / f"IndexedPin{pin}Data.inc").read_text()
    goal = int(re.search(r"^def goal : W := (\d+)", source, re.M)[1])
    dictionary = fixed_values(source, "wordDictionary")
    listed = re.search(r"^private def cutDictionary : List Cut := \[(.*)\]", source, re.M)[1]
    cuts = [(int(p), int(q)) for p, q in re.findall(r"⟨(\d+), (\d+)⟩", listed)]
    layers = {}
    for fuel, count in re.findall(r"^def level([3-8]) : IndexedLayer := ⟨(\d+),", source, re.M):
        fuel, count = int(fuel), int(count)
        keys = fixed_values(source, f"f{fuel}Key", count)
        words = [[dictionary[i] for i in digits(key, 12)] for key in keys]
        assert len(set(keys)) == count and keys == sorted(keys)
        assert all(goal not in ws and ws == sorted(set(ws)) for ws in words)
        layers[fuel] = Layer(
            keys, fixed_values(source, f"f{fuel}Cuts", count),
            variable_values(source, f"f{fuel}Moves", count), words,
        )
    assert sorted(layers) == list(range(3, 9))
    return source, goal, dictionary, cuts, layers


def digits(value, width):
    mask = (1 << width) - 1
    while value:
        yield value & mask
        value >>= width


def pack(values, width):
    return sum(value << (i * width) for i, value in enumerate(values))


def bit_signature(word, pairs):
    return sum(1 << i for i, (p, q) in enumerate(pairs) if (word >> p ^ word >> q) & 1)


def permutation_tables(pin, goal):
    fixed = 1 if pin == 0 else 2
    mappings = []
    for rest in permutations(range(fixed, 5)):
        coords = tuple(range(fixed)) + rest
        mapping = [sum(((row >> i) & 1) << d for i, d in enumerate(coords)) for row in range(32)]
        assert sum(((goal >> a) & 1) << b for a, b in enumerate(mapping)) == goal
        mappings.append(mapping)
    return mappings


def gate_words(a, b):
    for w in (a & b, a | b, a & ~b, b & ~a):
        yield min(w, WORD_MASK ^ w)


def union(values):
    acc = 0
    for value in values:
        acc |= value
    return acc


def variants(ws, fuel, goal, signature, full_mask, listed_mask):
    present = set(ws)
    for i, a in enumerate(ws):
        for j in range(i + 1, len(ws)):
            b = ws[j]
            remain = ws[:i] + ws[i + 1:j] + ws[j + 1:]
            cover = union(signature(w) for w in remain)
            a_mask = signature(a)
            b_mask = signature(b)
            for z in gate_words(a, b):
                if z == 0 or z in present:
                    continue
                assert z != goal
                new_cover = cover | signature(z)
                for keep in range(4):
                    if len(remain) + popcount(keep) + 1 > fuel:
                        continue
                    retained = ([a] if keep & 1 else []) + ([b] if keep & 2 else [])
                    seen = new_cover | (a_mask if keep & 1 else 0) | (b_mask if keep & 2 else 0)
                    next_words = [z] + retained + remain
                    missing = full_mask ^ seen
                    yield next_words, missing & listed_mask, missing == 0


def greedy_cover(rejected, pool, width):
    pending = {missing & pool for missing in rejected}
    assert 0 not in pending
    mandatory = union(m for m in pending if m & (m - 1) == 0)
    pending = [m for m in pending if not (m & mandatory)]
    selected = mandatory
    while pending:
        counts = [0] * width
        for missing in pending:
            while missing:
                bit = missing & -missing
                counts[bit.bit_length() - 1] += 1
                missing ^= bit
        chosen = 1 << max(range(width), key=counts.__getitem__)
        selected |= chosen
        pending = [missing for missing in pending if not (missing & chosen)]
    return selected


def cut_tests(missing, mask):
    hit = missing & mask
    return popcount(mask) if hit == 0 else popcount(mask & ((hit & -hit) - 1)) + 1


def pick_shared(batch, width):
    old_union = union(mask for mask, _ in batch)
    if len(batch) == 1:
        return old_union
    misses = [missing for _, trial in batch for missing, _ in trial]
    rejected = set(m for m in misses if m)
    all_cuts = (1 << width) - 1
    choices = {old_union, greedy_cover(rejected, old_union, width), greedy_cover(rejected, all_cuts, width)}
    return min(choices, key=lambda m: (sum(cut_tests(missing, m) for missing in misses), popcount(m), m))


def check_and_batch(pin, goal, cuts, layers, batch, upper_batch):
    assert all((goal >> p ^ goal >> q) & 1 for p, q in cuts)
    assert len(set(cuts)) == len(cuts)
    full = cuts + [(p, q) for p in range(32) for q in range(p + 1, 32)
                   if (goal >> p ^ goal >> q) & 1 and (p, q) not in cuts]
    full_mask = (1 << len(full)) - 1
    listed_mask = (1 << len(cuts)) - 1
    permutations_on_rows = permutation_tables(pin, goal)
    stride = 8 if len(permutations_on_rows) <= 8 else 32

    @lru_cache(None)
    def signature(word):
        return bit_signature(word, full)

    @lru_cache(None)
    def renamed(word, perm_id):
        return sum(((word >> p) & 1) << q for p, q in enumerate(permutations_on_rows[perm_id]))

    shared = {}
    for fuel, layer in layers.items():
        width = batch if fuel <= 5 else upper_batch if fuel == 6 else 1
        grouped = []
        before_tests = after_tests = candidate_count = arrows = selected_cuts = 0
        for start in range(0, len(layer.keys), width):
            group = []
            for row in range(start, min(start + width, len(layer.keys))):
                old_mask = layer.cuts[row]
                assert old_mask <= listed_mask
                words = layer.wires[row]
                targets = list(digits(layer.moves[row], 16))
                hits = 0
                trace = []
                for child, missed, exact in variants(words, fuel, goal, signature, full_mask, listed_mask):
                    admitted = not (old_mask & missed)
                    assert admitted == exact and (not exact or missed == 0), (fuel, row, child)
                    trace.append((missed, admitted))
                    if not admitted:
                        continue
                    entry = targets[hits]
                    hits += 1
                    assert entry > 0
                    dest, perm_id = divmod(entry - 1, stride)
                    transformed = sorted(renamed(w, perm_id) for w in child)
                    assert transformed == layers[fuel - 1].wires[dest], (fuel, row, dest, perm_id)
                assert hits == len(targets)
                arrows += hits
                group.append((old_mask, trace))

            mask = pick_shared(group, len(cuts))
            grouped.append(mask)
            selected_cuts += len(group) * popcount(mask)
            for old_mask, trace in group:
                for missed, admitted in trace:
                    assert (not (mask & missed)) == admitted
                    before_tests += cut_tests(missed, old_mask)
                    after_tests += cut_tests(missed, mask)
                    candidate_count += 1

        shared[fuel] = width, grouped
        print(f"pin{pin} fuel {fuel}: {len(layer.keys)} rows, {candidate_count} candidates, {arrows} hints, "
              f"{width}-row cut groups, mean cuts {selected_cuts / len(layer.keys):.1f}, "
              f"cut tests {before_tests} -> {after_tests} ({after_tests / before_tests:.2f}x)")
    return shared


def emit_index(blocks, lo=0, hi=None):
    if hi is None:
        hi = len(blocks)
    assert lo < hi
    if lo + 1 == hi:
        return blocks[lo]
    middle = (lo + hi) // 2
    return (f"(if block < {middle} then {emit_index(blocks, lo, middle)} "
            f"else {emit_index(blocks, middle, hi)})")


def emit_column(name, blocks, column_type, read):
    arg = "block" if len(blocks) > 1 else "_block"
    return (f"private def {name}Blocks ({arg} : Nat) : {column_type} :=\n  {emit_index(blocks)}\n"
            f"private def {name} (i : Nat) : Nat := {read}\n")


def emit_fixed(name, values, bits, index="i"):
    width = (bits + 3) // 4
    blocks = [f"{pack(values[start:start + 8], width * 4):#x}" for start in range(0, len(values), 8)]
    return emit_column(name, blocks, "Nat", f"readPacked {name}Blocks {width} {index}")


def emit_deltas(name, values, count):
    blocks = []
    decoded = []
    for start in range(0, len(values), count):
        rows = values[start:start + count]
        base = rows[0]
        bits = (rows[-1] - base).bit_length()
        payload = pack([v - base for v in rows], bits)
        blocks.append(f"({base:#x}, {bits}, {payload:#x})")
        for i in range(len(rows)):
            decoded.append(base + ((payload >> (bits * i)) & ((1 << bits) - 1)))
    assert decoded == values
    return emit_column(name, blocks, "Nat × Nat × Nat", f"readDeltaKey {name}Blocks {count} i")


def read_reduced(source, name):
    match = re.search(rf"^private def {name}Blocks [^\n]*\n(.*?)\n"
                      rf"private def {name} \(i : Nat\) : Nat := ([^\n]+)\n", source, re.M | re.S)
    blocks, reader = match[1], match[2]
    if reader.startswith("readDeltaKey "):
        per_block = int(reader.split()[2])
        return [base + ((payload >> (bits * i)) & ((1 << bits) - 1))
                for a, b, c in re.findall(rf"\(({NUMERAL}), (\d+), ({NUMERAL})\)", blocks)
                for base, bits, payload in [(int(a, 16), int(b), int(c, 16))]
                for i in range(per_block)]
    assert reader.startswith("readPacked ")
    width = int(reader.split()[2]) * 4
    group = re.search(r"\(i / (\d+)\)", reader)
    repeat = int(group[1]) if group else 1
    return [((int(block, 16) >> (width * i)) & ((1 << width) - 1))
            for block in re.findall(NUMERAL, blocks) for i in range(8) for _ in range(repeat)]


def verify_roundtrip(source, dictionary, layers, masks, word_bits):
    assert fixed_values(source, "wordDictionary") == dictionary
    for fuel, layer in layers.items():
        size = len(layer.keys)
        recovered = read_reduced(source, f"f{fuel}Key")[:size]
        actual_wires = [[dictionary[i] for i in digits(code, word_bits)] for code in recovered]
        assert actual_wires == layer.wires
        group, group_masks = masks[fuel]
        assert read_reduced(source, f"f{fuel}Cuts")[:size] == [group_masks[i // group] for i in range(size)]
        assert variable_values(source, f"f{fuel}Moves", size) == layer.moves


def render(source, dictionary, layers, masks, delta):
    word_bits = (len(dictionary) - 1).bit_length() if delta else 12
    original_key_chars = original_cut_chars = selected_key_chars = selected_cut_chars = 0
    for fuel, layer in layers.items():
        key_name = f"f{fuel}Key"
        cut_name = f"f{fuel}Cuts"
        key_match = column(source, key_name, "readPacked")
        cut_match = column(source, cut_name, "readPacked")
        original_key_chars += len(key_match[0])
        original_cut_chars += len(cut_match[0])

        cut_group, group_masks = masks[fuel]
        old_bits = int(cut_match[2]) * 4
        assert len(group_masks) == (len(layer.keys) + cut_group - 1) // cut_group
        assert all(mask < (1 << old_bits) for mask in group_masks)
        lookup = f"(i / {cut_group})" if cut_group > 1 else "i"
        cut_text = emit_fixed(cut_name, group_masks, old_bits, lookup)
        selected_cut_chars += len(cut_text)
        source = source[:cut_match.start()] + cut_text + source[cut_match.end():]

        words = [list(digits(key, 12)) for key in layer.keys]
        compressed = [pack(ids, word_bits) for ids in words]
        assert [list(digits(code, word_bits)) for code in compressed] == words
        assert compressed == sorted(compressed)
        key_text = emit_fixed(key_name, compressed, max(compressed).bit_length())
        if delta:
            key_text = min([key_text] + [emit_deltas(key_name, compressed, width) for width in (4, 8, 16)], key=len)
        selected_key_chars += len(key_text)
        source = source[:key_match.start()] + key_text + source[key_match.end():]
        if delta:
            source = source.replace(f"unpackKey wordDictionary 8 ({key_name} i)",
                                    f"unpackKeyBits wordDictionary {word_bits} 8 ({key_name} i)")
    print(f"Key columns {original_key_chars} -> {selected_key_chars} bytes; "
          f"cut columns {original_cut_chars} -> {selected_cut_chars} bytes.")
    verify_roundtrip(source, dictionary, layers, masks, word_bits)
    return source


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pin", type=int, choices=[0, 2])
    parser.add_argument("--batch", type=int, default=16)
    parser.add_argument("--upper-batch", type=int, default=8)
    parser.add_argument("--cuts-only", action="store_true")
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    if args.batch < 1 or args.upper_batch < 1:
        raise ValueError("Cut group sizes must be positive")
    source, goal, dictionary, cuts, layers = parse(args.pin)
    masks = check_and_batch(args.pin, goal, cuts, layers, args.batch, args.upper_batch)
    out = render(source, dictionary, layers, masks, not args.cuts_only)
    args.out.write_text(out)
    original_bytes, out_bytes = len(source.encode()), len(out.encode())
    print(f"Total {original_bytes} -> {out_bytes} bytes, saving {original_bytes - out_bytes} bytes.")
