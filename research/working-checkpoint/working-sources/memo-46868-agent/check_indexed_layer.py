"""Emit kernel obligations for a contiguous block of one L-meta-46868 layer."""

import argparse
from pathlib import Path
import re


SCRATCH = Path(__file__).resolve().parent
INVERSE_ORDER = {
    0: [0, 1, 2, 4, 3, 5, 6, 7, 12, 18, 13, 19, 8, 10, 14, 20, 16, 22, 9, 11, 15, 21, 17, 23],
    2: [0, 1, 2, 4, 3, 5],
}


def merge_proofs(names):
    if len(names) == 1:
        return names[0]
    mid = len(names) // 2
    return f'(rowsChecked_merge {merge_proofs(names[:mid])} {merge_proofs(names[mid:])})'


def common_source(reduced=False):
    names = (
        'Certificate46868.lean', 'FastRows46868.inc', 'Symmetries46868.inc',
        'MaskedPermutations46868.inc', 'ConcreteMasked46868.inc', 'IndexedCertificate46868.inc',
        'CheckedBlocks46868.inc',
    )
    parts = [(SCRATCH / name).read_text() for name in names]
    # Only the conversion from tables is used for the shift/mask actions.
    parts[2] = parts[2].split('\ndef pin0Perm0', 1)[0] + '\nend Certificate46868.ConcreteSymmetries\n'
    if reduced:
        parts.append((SCRATCH / 'ReducedIndexedReaders46868.inc').read_text())
    return parts


def row_obligations(name, start, size, block, proof_leaf=None):
    parts = []
    names = []
    for at in range(start, start + size, block):
        theorem = f'{name}At{at}'
        names.append(theorem)
        bounds = f'RowsChecked {name} {at} {min(block, start + size - at)}'
        if proof_leaf is None:
            proof = 'rowsChecked_of_block (by decide +kernel)'
        else:
            proof = f'''by
  repeat' first
  | apply rowsChecked_split {proof_leaf}
    · decide
  | exact rowsChecked_of_block (by decide +kernel)'''
        parts.append(f'''set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem {theorem} : {bounds} := {proof}''')
    parts.append(f'''theorem {name}Done : RowsChecked {name} {start} {size} :=
  {merge_proofs(names)}''')
    return parts


def render(pin, fuel, start, count, block, reduced=False, proof_leaf=None):
    data = (SCRATCH / f'{"Reduced" if reduced else ""}IndexedPin{pin}Data.inc').read_text()
    matches = list(re.finditer(r'(?m)^private def f([3-8])KeyBlocks ', data))
    end = data.index('\ndef fullLayers ', matches[-1].start())
    starts = [m.start() for m in matches] + [end]
    actual = {int(m[1]): data[starts[i]:starts[i + 1]].strip() for i, m in enumerate(matches)}
    width = int(re.search(rf'def level{fuel} : IndexedLayer := ⟨(\d+),', actual[fuel])[1])
    size = width - start if count is None else count
    if block < 1 or start < 0 or size < 1 or start + size > width:
        raise ValueError('Requested row range is outside the certificate layer')

    parts = common_source(reduced)
    parts.append(data[:starts[0]].strip())
    if fuel > 3:
        parts.append(actual[fuel - 1])
    parts.append(actual[fuel])
    predecessor = 'emptyLayer' if fuel == 3 else 'level' + str(fuel - 1)
    parts.append(f'''def checkActions : List SymAction := maskedActions MaskedPermutations.pin{pin} {INVERSE_ORDER[pin]}

def checkThisRow : Nat → Bool := checkRow goal checkActions {predecessor} level{fuel} {fuel}''')
    parts.extend(row_obligations('checkThisRow', start, size, block, proof_leaf))
    parts.append(f'end Certificate46868.IndexedSearch.Pin{pin}\n')
    return '\n\n'.join(parts), width, size


def render_full(pin, glue_only=False):
    data = (SCRATCH / f'IndexedPin{pin}Data.inc').read_text()
    parts = common_source() + [data, f'namespace Certificate46868.IndexedSearch.Pin{pin}']
    parts.append(f'def checkActions : List SymAction := maskedActions MaskedPermutations.pin{pin} {INVERSE_ORDER[pin]}')
    widths = dict((int(f), int(n)) for f, n in re.findall(r'def level([3-8]) : IndexedLayer := ⟨(\d+),', data))
    for fuel, width in sorted(widths.items()):
        name = f'check{fuel}'
        parts.append(f'def {name} : Nat → Bool := checkRow goal checkActions (fullLayers {fuel - 1}) (fullLayers {fuel}) {fuel}')
        if not glue_only:
            parts.extend(row_obligations(name, 0, width, {3: 8, 4: 8, 5: 8, 6: 4, 7: 2, 8: 1}[fuel]))
    checks = ' '.join(f'check{fuel}Done' for fuel in sorted(widths))
    if glue_only:
        for fuel, width in sorted(widths.items()):
            parts.append(f'variable (check{fuel}Done : RowsChecked check{fuel} 0 {width})')
        parts.append(f'include {checks}')
    lines = ['theorem allRows : ∀ k ≤ 8, ∀ i < (fullLayers k).count,',
             '    checkRow goal checkActions (fullLayers (k-1)) (fullLayers k) k i = true := by',
             '  intro k hk i hi',
             '  have possible : ' + ' ∨ '.join(f'k = {i}' for i in range(9)) + ' := by omega',
             '  rcases possible with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl']
    for fuel in range(9):
        if fuel in widths:
            lines.append(f'  · exact check{fuel}Done i (by omega) (by simpa only [fullLayers, level{fuel}] using hi)')
        else:
            lines.append('  · simp only [fullLayers, emptyLayer, Nat.not_lt_zero] at hi')
    parts.append('\n'.join(lines))
    if glue_only:
        parts.append(f'omit {checks}')
    parts.append(f'''def roots : List W := [65535, 16711935, 252645135, 858993459, 1431655765]

{f'include {checks}' if glue_only else ''}
theorem noEight (essential : ∀ x ∈ roots, ∃ c : Cut, cutBit c goal = true ∧
    ∀ y ∈ roots, cutBit c y = true → y = x) : ¬build gate goal 8 roots.toFinset :=
  indexedLayers_refute_build goal checkActions fullLayers
    (maskedActions_sound _ _ _ MaskedPermutations.pin{pin}Valid)
    8 {f'(allRows {checks})' if glue_only else 'allRows'} roots (by decide) 0 (by decide) (by decide +kernel) essential

end Certificate46868.IndexedSearch.Pin{pin}
''')
    return '\n\n'.join(parts), sum(widths.values()), sum(widths.values())


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('pin', type=int, choices=(0, 2))
    cli.add_argument('fuel', choices=['full', *map(str, range(3, 9))])
    cli.add_argument('out', type=Path)
    cli.add_argument('--start', type=int, default=0)
    cli.add_argument('--count', type=int)
    cli.add_argument('--block', type=int, default=8)
    cli.add_argument('--proof-leaf', type=int)
    cli.add_argument('--reduced', action='store_true')
    cli.add_argument('--glue-only', action='store_true')
    args = cli.parse_args()
    if args.fuel == 'full':
        lean, width, size = render_full(args.pin, args.glue_only)
    else:
        lean, width, size = render(args.pin, int(args.fuel), args.start, args.count, args.block,
                                   args.reduced, args.proof_leaf)
    args.out.write_text(lean)
    print(f'pin {args.pin}, fuel {args.fuel}, checking {size} of {width} rows')
