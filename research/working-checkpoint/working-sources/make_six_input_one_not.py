"""Prove the short one-NOT case separately from the binary-gate count."""

from itertools import combinations
import argparse
import json
from pathlib import Path
import re
import subprocess

import adapt_one_not_checker as checker
import find_graph_binary_bounds as binary
import make_six_input_binary_proof as generic
from short_six_input_targets import costs


ROOT = Path('.pnp-local')
VARIABLES = range(6)


def samples(terms):
    positive = {a for a in range(64) if generic.evaluate(terms, a)}
    negative = set(range(64)) - positive
    maximal = {a for a in negative if all(a | (1 << i) in positive
                                           for i in VARIABLES if not a >> i & 1)}
    pairs = {(p, q) for p in terms for q in maximal | {0}}
    pairs |= {(q | (1 << i), q) for q in negative for i in VARIABLES if q | (1 << i) in positive}
    position = 63
    values = {}
    intervals = []
    for axis in (0, 1):
        groups = []
        for group in sorted({pair[axis] for pair in pairs}):
            start = position
            for pair in sorted(pairs):
                if pair[axis] == group:
                    position += 1
                    values[position] = pair
            position += 1
            groups.append((start, position))
        intervals.append(groups)
    width = position + 1
    active = sum(1 << i for i in values)
    boundaries = [sum(1 << b for _, b in intervals[side]) for side in (0, 1)]
    out = active | sum(1 << a for a in positive)
    wires = []
    for vertex in VARIABLES:
        wire = sum(1 << a for a in range(64) if a >> vertex & 1)
        wire |= sum(1 << i for i, (yes, _) in values.items() if yes >> vertex & 1)
        wire |= sum(1 << (width + i) for i, (_, no) in values.items() if no >> vertex & 1)
        wires.append(wire)
    return width, intervals, [active, *boundaries, *wires, 0, 0, out]


def projections(unit, table, terms):
    binary.core_width = 5
    binary.needed.cache_clear()
    binary.small_table.cache_clear()
    binary.lower.cache_clear()
    restrictions = {}
    for depth in (3, 2, 1):
        restrictions[depth] = []
        for omit in combinations(VARIABLES, depth):
            mask = sum(1 << v for v in omit)
            core = tuple(t for t in terms if t & mask == 0)
            if core:
                restrictions[depth].append((mask, core))
    terminals = [(unit, table, core) for entries in restrictions.values()
                 for _, core in entries]
    binary.costs = costs(terminals)
    return {depth: sorted((mask, binary.lower(core)[0]) for mask, core in entries)
            for depth, entries in restrictions.items()}


def one_not_source(row, plan, split_width):
    namespace = row['module'] + '_aux.OneNot'
    text = checker.REFERENCE.read_text()
    text = text.replace('PEqualNP.Outside.L_meta_34776', namespace).replace('L_meta_34776.X', namespace + '.X')
    terms = tuple(plan['terms'])
    width, seqs, words = samples(terms)
    tables = projections(plan['id'], plan['table'], terms)
    print('One-NOT projection bounds', tables[1], flush=True)
    for i, word in enumerate(words):
        text = checker.replace_line(text, f'bigNat_{i}', 'Nat', hex(word))
    text = checker.replace_line(text, 'NN', 'Nat', width)
    for axis, bounds in zip('XY', seqs):
        text = checker.replace_line(text, f'segs{axis}', 'List (ℕ × ℕ)', bounds)
    for level, values in tables.items():
        text = checker.replace_line(text, f'rt{level}', 'List (ℕ × ℕ)', values)
    text = checker.replace_line(text, 'rawP', 'List ℕ', '[' + ', '.join(f'bigNat_{i}' for i in range(3, 9)) + ']')
    text = text.replace('List.range 8', 'List.range 6').replace('Fin 8', 'Fin 6').replace('rawP.length = 8', 'rawP.length = 6')

    start = text.index(checker.REDUCTION_OPTIONS + 'theorem r3')
    tail = text.index('open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity\nsection circuit', start)
    text = (text[:start] + checker.projection_checks(tables[1], width, words, split_width)
            + checker.root_checks(len(plan['circuit']), width, words, split_width) + '\n' + text[tail:])
    text = text.split('\nsection onenot\n', 1)[0] + '\n'
    formula = ' || '.join('(' + ' && '.join(f'x {v}' for v in VARIABLES if t >> v & 1) + ')' for t in terms)
    bit_formula = ' ||| '.join('(' + ' &&& '.join(f'rawP.getD {v} 0' for v in VARIABLES if t >> v & 1) + ')' for t in terms)
    text, matched = re.subn(r'^def f \(x : Fin 6 → Bool\) : Bool := .*$',
                            'def f (x : Fin 6 → Bool) : Bool := ' + formula, text, flags=re.M)
    assert matched == 1
    text = checker.replace_line(text, 'EF', 'ℕ', bit_formula)
    return text + f'\nend {namespace}\n'


def binary_proof(plan):
    terms = tuple(plan['terms'])
    binary.core_width = 4
    binary.needed.cache_clear()
    binary.small_table.cache_clear()
    look = sorted(binary.needed(terms))
    counts = subprocess.check_output([str(ROOT / 'tmp/four_input_binary_cost')],
                                     input=''.join(f'{m}\n' for m in look), text=True)
    binary.costs = {int(m[0]): int(m[1]) for m in map(str.split, counts.splitlines())}
    binary.lower.cache_clear()
    n, work, tree = binary.lower(terms)
    if n + 2 < len(plan['circuit']):
        binary.core_width = 5
        binary.needed.cache_clear()
        binary.small_table.cache_clear()
        binary.lower.cache_clear()
        binary.costs = {table: min(cost, 8) for table, cost in
                        costs([(plan['id'], plan['table'], terms)]).items()}
        n, work, tree = binary.lower(terms)
    if n + 2 < len(plan['circuit']):
        raise ValueError('The projection bound does not restrict the circuit to at most one NOT')
    return dict(plan, binary=n, proof=tree, work=work)


def render(row, plan, split_width):
    one_not = one_not_source(row, plan, split_width)
    reduced = binary_proof(plan)
    n = reduced['binary']
    source = generic.REFERENCE.read_text().split('\nend CoreSearch\n', 1)[0] + '\nend CoreSearch\n'
    namespace = row['module'] + '_aux'
    source = source.replace('PEqualNP.Outside.L_meta_34908_aux', namespace).replace('Fin 8', 'Fin 6')
    proof, lower = generic.build_proof(reduced, plan['terms'], {}, False, False)
    hi, lo = divmod(plan['table'], 2 ** 32)
    table = f'{hi} * 2 ^ 32 + {lo}'
    gates = ', '.join(f'⟨.{op}, [{a}, {b}]⟩' for op, a, b in plan['circuit'])
    required = len(plan['circuit'])
    marker = '  obtain ⟨k, hk, p⟩ := toProg gs hg o'
    start = source.index(marker)
    end = source.index('  have h := hl k p', start)
    count = source[start:end] + '  exact (hl k p).trans hk\n'
    limits = generic.LIMITS
    lhs = source.removeprefix('import PEqualNP.Defs\n\n')
    return one_not + '\n' + lhs + f'''
def target : F := fun x => Nat.testBit ({table}) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

theorem weaker {{n m : ℕ}} {{f : F}} (h : n ≤ m) (hl : Low m f) : Low n f := fun k p => h.trans (hl k p)

{proof}

theorem binary_count {{n : ℕ}} {{f : F}} (hl : Low n f) (gs : List Gate) (o : ℕ)
    (hg : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2)
    (he : ∀ x : X, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = f x) :
    n ≤ (gs.filter fun g => !isNot g).length := by
{count}

theorem gateCount (gs : List Gate) : (gs.filter fun g => !isNot g).length + OneNot.notCnt gs = gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    cases h : g.op <;> simp [isNot, OneNot.notCnt, OneNot.isNotOp, h] at ih ⊢ <;> omega

{limits}theorem same_table : ∀ x : X, target x = OneNot.f x := by decide +kernel

def witness : Circuit := ⟨[{gates}], {plan['output']}⟩

theorem witness_mono : Monotone2 witness := by simp [Monotone2, witness]

{limits}theorem witness_eval : ∀ x : X, witness.eval (List.ofFn x) = target x := by decide +kernel

end {namespace}

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity {namespace} in
theorem {row['module']} :
{row['statement']} := by
  intro s h
  change HasCircuitSize 6 target s at h
  by_cases enough : {required} ≤ s
  · exact ⟨witness, witness_mono, enough, witness_eval⟩
  · obtain ⟨⟨gs, out⟩, hfit, hsize, heval⟩ := h
    have legal : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2 := by
      simpa only [FanInTwo, Set.mem_insert_iff, Set.mem_singleton_iff] using hfit
    have hasBin := binary_count {lower} gs out legal heval
    have hcap : gs.length < {required} := by
      change gs.length ≤ s at hsize
      omega
    have ht : OneNot.notCnt gs ≤ 1 := by have := gateCount gs; omega
    have heval' : ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs, out⟩ (List.ofFn x) = OneNot.f x :=
      fun x => (heval x).trans (same_table x)
    exact False.elim (OneNot.iroot gs.length hcap ((OneNot.bridge ⟨gs, out⟩ hfit heval').mono le_rfl ht subset_rfl))
'''


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('unit')
    parser.add_argument('hits', type=Path)
    parser.add_argument('output', type=Path)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--runtime-source', action='store_true')
    mode.add_argument('--stage', action='store_true')
    parser.add_argument('--split-width', type=int, default=0)
    args = parser.parse_args()
    plan = next(r for r in json.loads(args.hits.read_bytes()) if r['id'] == args.unit)
    receipt = (ROOT / f'runs/{args.unit}.json').read_bytes()
    row = json.loads(receipt)['gap']
    if row['statement'].count(f'{plan["table"] >> 32} * 2 ^ 32 + {plan["table"] % 2**32}') != 2:
        raise ValueError('The lease does not match the circuit table')
    source = one_not_source(row, plan, 0) if args.runtime_source else render(row, plan, args.split_width)
    assert len(source.encode()) < 524288
    args.output.write_text(source)
    if args.stage:
        generic.stage_proof(args.unit, receipt, source)
    print('Source bytes', len(source.encode()), flush=True)
