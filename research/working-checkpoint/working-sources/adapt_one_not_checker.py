"""Instantiate the accepted one-NOT checker with a Desk graph and samples."""

import argparse
from itertools import combinations
import json
from pathlib import Path
import random
import re
import subprocess

import find_graph_binary_bounds as binary
from construct_graph_upper import exact_cover, evaluate, graph_mask, input_masks


WORK = Path('.pnp-local')
REFERENCE = Path('pequalnp-proofs/lean/PEqualNP/Outside/L_meta_34776.lean')
VARIABLES = range(8)
REDUCTION_OPTIONS = 'set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n'


def word_expr(word):
    chunks = []
    while word >= 2**64:
        chunks.append(word % 2**64)
        word >>= 64
    value = hex(word)
    for chunk in reversed(chunks):
        value = f'Nat.lor (Nat.shiftLeft ({value}) 64) {hex(chunk)}'
    return value


def graph_samples(edge_masks):
    positive = {row for row in range(256) if any(row & e == e for e in edge_masks)}
    negative = set(range(256)) - positive
    maximal = {row for row in negative if all(row | (1 << i) in positive
                                             for i in VARIABLES if not row >> i & 1)}
    contrasts = {(edge, row) for edge in edge_masks for row in maximal}
    contrasts |= {(edge, 0) for edge in edge_masks}
    contrasts |= {(row | (1 << i), row) for row in negative for i in VARIABLES
                  if row | (1 << i) in positive}

    rng = random.Random(34776)
    first = sorted(set(edge_masks) | maximal | {0})
    if len(first) > 64:
        raise ValueError('The initial table exceeds 64 samples')
    first += sorted(rng.sample(sorted(positive - set(first)), 64 - len(first)))

    position = 63
    paired = {}
    groups = []
    for coordinate in (0, 1):
        ranges = []
        for assignment in sorted({pair[coordinate] for pair in contrasts}):
            start = position
            for pair in sorted(contrasts):
                if pair[coordinate] == assignment:
                    position += 1
                    paired[position] = pair
            position += 1
            ranges.append((start, position))
        groups.append(ranges)

    width = position + 1
    active = sum(1 << i for i in paired)
    boundaries = [sum(1 << b for _, b in ranges) for ranges in groups]
    output = active | sum(1 << i for i, row in enumerate(first) if row in positive)
    wires = []
    for vertex in VARIABLES:
        word = sum(1 << i for i, row in enumerate(first) if row >> vertex & 1)
        word |= sum(1 << i for i, (yes, _) in paired.items() if yes >> vertex & 1)
        word |= sum(1 << (width + i) for i, (_, no) in paired.items() if no >> vertex & 1)
        wires.append(word)
    return width, groups, [active, *boundaries, *wires, output]


def projections(edge_masks):
    binary.core_width = 5
    wanted = sorted(binary.needed(tuple(sorted(edge_masks))))
    results = subprocess.run([str(WORK / 'tmp/five_input_binary_cost')],
                             input=''.join(f'{value}\n' for value in wanted),
                             text=True, capture_output=True, check=True).stdout
    binary.costs = {int(fields[0]): int(fields[1])
                    for fields in map(str.split, results.splitlines())}
    binary.lower.cache_clear()
    tables = {}
    for n in (3, 2, 1):
        rows = []
        for vertices in combinations(VARIABLES, n):
            removed = sum(1 << i for i in vertices)
            terms = tuple(sorted(e for e in edge_masks if not e & removed))
            if terms:
                bound = binary.lower(terms)[0]
                rows.append((removed, bound))
        tables[n] = sorted(rows)
    return tables


def replace_line(source, name, typ, value):
    pattern = rf'^def {name} : [^\n]+\n'
    source, count = re.subn(pattern, f'def {name} : {typ} := {value}\n', source, flags=re.M)
    if count != 1:
        raise ValueError(f'Expected exactly one definition of {name}, found {count}')
    return source


def hash_groups(width, words, removed, count):
    pair_mask = words[0]
    columns = words[3:11]
    discard = 0
    for i, column in enumerate(columns):
        if removed >> i & 1:
            discard |= column | (column >> width)
    pairs = pair_mask & ~discard
    projection = pairs | (pairs << width) | ((2**64 - 1) & ~discard)
    inputs = sorted({column & projection for column in columns} - {0, projection})
    keys = sorted({(a + b) % 214 for a, b in combinations(inputs, 2)})
    used = sum(1 << key for key in keys)
    masks = [(0, 1), ((2**214 - 1) ^ used, 0)]
    for i in range(0, len(keys), count):
        masks.append((sum(1 << key for key in keys[i:i + count]), 0))
    return masks


def split_check(name, removed, lower, minors, masks, hs):
    cases = ' | '.join(['rfl'] * len(masks))
    tests = [f'{name}_t{t}_{i}' for t in (0, 1) for i in range(len(masks))]
    lines = [f'def {name}_H{i} : ℕ := {word_expr(mask)}' for i, (mask, _) in enumerate(masks)]
    parts = ', '.join(f'({name}_H{i}, {phase})' for i, (_, phase) in enumerate(masks))
    lines.append(f'def {name}_parts : List (ℕ × ℕ) := [{parts}]')
    for t in (0, 1):
        for i, (_, phase) in enumerate(masks):
            lines.append(f'''{REDUCTION_OPTIONS}lemma {name}_t{t}_{i} :
    chk [] ({minors}) {removed} {lower - 1} {t} {name}_H{i} {phase} = false := by decide +kernel''')
    lines.append(f'''lemma {name} : Imp [] {removed} {lower} := by
  apply imp_of (Or.inl rfl) (Q := {minors}) (by decide +kernel) (by decide) {hs}
  right
  intro t ht
  have : t < 2 := by omega
  refine ⟨{name}_parts, by decide +kernel, ?_⟩
  intro p hp
  simp only [{name}_parts, List.mem_cons, List.not_mem_nil, or_false] at hp
  interval_cases t <;> rcases hp with {cases}''')
    lines.extend(f'  · exact {t}' for t in tests)
    return '\n'.join(lines) + '\n'


def projection_checks(first, width, words, split_width):
    sections = []
    for depth, minors, ih in ((3, '[]', '(by simp)'), (2, 'rt3', 'i3')):
        sections.append(f'''{REDUCTION_OPTIONS}theorem r{depth} : rt{depth}.all
    (fun e => okE [] (pr ({minors}) e.1) e) = true := by decide +kernel
lemma i{depth} : ∀ e ∈ rt{depth}, Imp [] e.1 e.2 := okAll r{depth} {ih}
''')
    inherited = '(fun e he => apI i2 i3 e (List.mem_of_mem_filter he))'
    for removed, lower in first:
        name = f'ir_{removed}'
        minors = f'pr (rt2 ++ rt3) {removed}'
        if split_width and lower >= 12:
            masks = hash_groups(width, words, removed, split_width)
            sections.append(split_check(name, removed, lower, minors, masks, inherited))
        else:
            sections.append(f'''{REDUCTION_OPTIONS}lemma test_{removed} :
    okE [] ({minors}) ({removed}, {lower}) = true := by decide +kernel
lemma {name} : Imp [] {removed} {lower} := imp_okE (Or.inl rfl) test_{removed} {inherited}
''')
    cases = ' | '.join(['rfl'] * len(first))
    use = '\n'.join(f'  · exact ir_{removed}' for removed, _ in first)
    sections.append(f'''lemma i1 : ∀ e ∈ rt1, Imp [] e.1 e.2 := by
  intro e he
  simp only [rt1, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with {cases}
{use}
''')
    return '\n'.join(sections)


def root_checks(size, width, words, split_width):
    if split_width:
        prefix = 'lemma ir : ∀ e ∈ rt, Imp [] e.1 e.2 := apI (apI i1 i2) i3\n'
        masks = hash_groups(width, words, 0, split_width)
        return prefix + split_check('iroot', 0, size, 'rt', masks, 'ir')
    return f'''lemma ir : ∀ e ∈ rt, Imp [] e.1 e.2 := apI (apI i1 i2) i3
{REDUCTION_OPTIONS}theorem root_p : pOk 0 rt = true := by decide +kernel
{REDUCTION_OPTIONS}theorem root0 : chk [] rt 0 {size - 1} 0 FF 1 = false := by decide +kernel
{REDUCTION_OPTIONS}theorem root1 : chk [] rt 0 {size - 1} 1 FF 1 = false := by decide +kernel
lemma iroot : Imp [] 0 {size} := imp_ts (Or.inl rfl) root_p (by decide) ir (fun t ht => by
  have : t < 2 := by omega
  interval_cases t
  · exact one root0
  · exact one root1)
'''


def witness_section(text, gates, card_edges, statement, lower):
    size = len(gates)
    output = size + 7
    gate_list = '[' + ', '.join(f'⟨.{op}, [{a}, {b}]⟩' for op, a, b in gates) + ']'
    text = replace_line(text, 'onWit', 'List Gate', gate_list)
    base_edges = '[0, 3, 0, 4, 3, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 5, 6, 0, 7, 1, 7, 3, 7, 4, 7]'
    card_edges = str(card_edges)
    text = text.replace(base_edges, card_edges)
    text = text.replace('rcases hg with ' + ' | '.join(['rfl'] * 14),
                        'rcases hg with ' + ' | '.join(['rfl'] * size))
    text = text.replace('onWit, 21', f'onWit, {output}').replace('⟨onWit, 21,', f'⟨onWit, {output},')
    text = text.replace('14 ≤ gates.length', f'{size} ≤ gates.length').replace('onWit.length = 14', f'onWit.length = {size}')
    if lower != size:
        final = text.index('theorem onFinal :')
        end = text.index('\nend onenot', final)
        helper = text[final:end]
        signature = helper.split(' := by\n', 1)[0].split(' → ∃ (gates\' : List', 1)[0]
        proof = helper[helper.index('  intro gates o hfit hone hev'):helper.index('  have hw :')]
        proof = proof.replace(f'  have hge : {size} ≤ gates.length := by\n    by_contra hlt\n    exact',
                              '  by_contra hlt\n  exact')
        namespace = text[end:].splitlines()[2]
        text = (text[:final] + signature.replace('theorem onFinal', 'theorem lowerBound') +
                f' → {lower} ≤ gates.length := by\n' + proof + '\nend onenot\n' + namespace + '\n')
        return text
    header = text.rindex('theorem PEqualNP.Outside.')
    name, old = text[header:].split(' :\n', 1)
    _, proof = old.split(' :=\n', 1)
    return text[:header] + name + ' :\n' + statement + ' :=\n' + proof


def instantiate(unit, output, parts, override_path, split_width, partial):
    card = json.loads((WORK / f'runs/{unit}.json').read_bytes())['gap']
    statement = card['statement']
    match = re.fullmatch(r'L-meta-(\d+)', unit)
    if match is None or card['id'] != unit:
        raise ValueError('Expected a graph unit with a claim response')
    parsed = re.findall(r'\[([0-7](?:, [0-7])+)\] : List ℕ', statement)
    if len(set(parsed)) != 1 or statement.count('Fin 8 → Bool') != 2:
        raise ValueError('The Desk statement has an unexpected graph signature')
    card_edges = list(map(int, parsed[0].split(', ')))
    edges = list(zip(card_edges[::2], card_edges[1::2]))
    edge_masks = tuple(sorted(1 << a | 1 << b for a, b in edges))
    gates, _ = exact_cover(edges, 13, random.Random(35388), 180)
    if not gates or len(gates) > 15:
        raise ValueError('Could not find a monotone circuit at the supported size')
    samples = input_masks(8)
    assert evaluate(gates, samples)[-1] == graph_mask(edges, samples)
    width, groups, words = graph_samples(edge_masks)
    tables = projections(edge_masks)
    if override_path is not None:
        updated = {n: {z: b for z, b in rows} for n, rows in tables.items()}
        for z, bound in json.loads(override_path.read_bytes()):
            depth = bin(z).count('1')
            if depth not in updated or z not in updated[depth] or not 1 <= bound <= 15:
                raise ValueError(f'Unknown projection or invalid bound: {z}, {bound}')
            updated[depth][z] = bound
        tables = {n: sorted(rows.items()) for n, rows in updated.items()}
    if partial:
        # Keep only the chosen one-vertex restriction and the bounds that feed it.
        pin, lower = partial
        if (pin, lower - 1) not in tables[1] or lower >= len(gates):
            raise ValueError('The chosen restriction must reach one below the partial root bound')
        tables = {n: [(z, b) for z, b in rows if z & pin == pin] for n, rows in tables.items()}
    print(unit, len(gates), width, ', '.join(f'{z}:{b}' for z, b in tables[1]), flush=True)

    text = REFERENCE.read_text().replace('L_meta_34776', 'L_meta_' + match[1])
    for i, word in enumerate(words):
        text = replace_line(text, f'bigNat_{i}', 'Nat', word_expr(word))
    text = replace_line(text, 'NN', 'Nat', width)
    for side, intervals in zip('XY', groups):
        text = replace_line(text, f'segs{side}', 'List (ℕ × ℕ)', intervals)
    for depth, rows in tables.items():
        text = replace_line(text, f'rt{depth}', 'List (ℕ × ℕ)', rows)
    start = text.index(REDUCTION_OPTIONS + 'theorem r3')
    tail = text.index('open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity\nsection circuit', start)
    checks = projection_checks(tables[1], width, words, split_width)
    if parts == 'projections':
        namespace = f'PEqualNP.Outside.L_meta_{match[1]}'
        text = text[:start] + checks + f'\nend {namespace}\n'
    else:
        lower = partial[1] if partial else len(gates)
        text = text[:start] + checks + root_checks(lower, width, words, split_width if not partial else 0) + '\n' + text[tail:]
        formula = ' || '.join(f'(x {a} && x {b})' for a, b in edges)
        bit_formula = ' ||| '.join(f'(rawP.getD {a} 0 &&& rawP.getD {b} 0)' for a, b in edges)
        text, count = re.subn(r'^def f \(x : Fin 8 → Bool\) : Bool := .*$',
                             f'def f (x : Fin 8 → Bool) : Bool := {formula}', text, flags=re.M)
        if count != 1:
            raise ValueError('Expected one graph formula')
        text = replace_line(text, 'EF', 'ℕ', bit_formula)
        text = witness_section(text, gates, card_edges, statement, lower)
    output.write_text(text)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('unit')
    parser.add_argument('output', type=Path)
    parser.add_argument('--parts', choices=('projections', 'complete'), default='complete')
    parser.add_argument('--bounds', type=Path)
    parser.add_argument('--split-width', type=int, default=0)
    parser.add_argument('--partial', type=int, nargs=2, metavar=('PIN', 'LOWER'))
    args = parser.parse_args()
    instantiate(args.unit, args.output, args.parts, args.bounds, args.split_width, args.partial)
