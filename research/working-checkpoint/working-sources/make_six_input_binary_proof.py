"""Render an exact Table 2 proof using zero-cost negations and pinning."""

import argparse
from datetime import datetime, timezone
from itertools import product
import json
import os
from pathlib import Path
import re

import find_graph_binary_bounds as binary


WORK = Path('.pnp-local')
REFERENCE = Path('pequalnp-proofs/lean/PEqualNP/Outside/L_meta_34908.lean')
LIMITS = 'set_option maxRecDepth 16000 in\nset_option maxHeartbeats 0 in\n'
OP_SLICES = '''
def replayOpSlice (n : Nat) (roots : List Nat) (i j : Nat) : Bool :=
  roots.sublists.any fun ws =>
    viable n ws && match n with
    | 0 => false
    | k + 1 =>
      match (pairs ws)[i]? with
      | none => false
      | some (a, b, r) =>
        match (natOps a b)[j]? with
        | none => false
        | some w => natDispatchOp (k + 2 - ws.length) (natOptimized k) a b r w

theorem replayOpSlices {n i : Nat} {roots : List Nat}
    (checked : ∀ j : Nat, j < 4 → replayOpSlice n roots i j = false) :
    replaySlice n roots i = false := by
  cases e : replaySlice n roots i
  · rfl
  · unfold replaySlice at e
    obtain ⟨ws, hw, hits⟩ := List.any_eq_true.mp e
    obtain ⟨hv, hit⟩ := Bool.and_eq_true_iff.mp hits
    cases n with
    | zero => simp at hit
    | succ k =>
      cases hp : (pairs ws)[i]? with
      | none => simp [hp] at hit
      | some triple =>
        obtain ⟨a, b, r⟩ := triple
        simp only [hp, natDispatch] at hit
        obtain ⟨w, hmem, hw⟩ := List.any_eq_true.mp hit
        obtain ⟨j, hj, hval⟩ := List.mem_iff_getElem.mp hmem
        have short : j < 4 := by simpa only [natOps, List.length_cons, List.length_nil] using hj
        have yes : replayOpSlice (k + 1) roots i j = true := by
          unfold replayOpSlice
          apply List.any_eq_true.mpr
          refine ⟨ws, ‹ws ∈ roots.sublists›, Bool.and_eq_true_iff.mpr ⟨hv, ?_⟩⟩
          simp only [hp, List.getElem?_eq_getElem hj, hval]
          exact hw
        rw [checked j short] at yes
        contradiction
'''


def evaluate(terms, a):
    return any(a & t == t for t in terms)


def conditions(terms, pin, value):
    bit = 1 << pin
    a = next(a for a in range(64) if a & bit == 0 and evaluate(terms, a) != evaluate(terms, a | bit))
    restricted = binary.pin(terms, pin, value)
    yes = next(a for a in range(64) if evaluate(restricted, a))
    no = next(a for a in range(64) if not evaluate(restricted, a))
    return f'(good_at {a} {yes} {no} (by decide +kernel))'


def sample(terms, variables):
    points = [sum(1 << v for use, v in zip(bits, variables) if use)
              for bits in product((0, 1), repeat=len(variables))]
    yes = [p for p in points if evaluate(terms, p)]
    no = [p for p in points if not evaluate(terms, p)]
    ordered = sorted(product(no, yes), key=lambda pair: (bin(pair[0] ^ pair[1]).count('1'), pair))
    pairs = []
    if len(variables) == 5:
        todo_no, todo_yes = set(no), set(yes)
        for a, b in ordered:
            if a in todo_no and b in todo_yes:
                pairs.append((a, b))
                todo_no.remove(a)
                todo_yes.remove(b)
        for a, b in ordered:
            if a in todo_no or b in todo_yes:
                pairs.append((a, b))
                todo_no.discard(a)
                todo_yes.discard(b)
    taken = set(pairs)
    pairs = (pairs + [pair for pair in ordered if pair not in taken])[:32]
    pairs = (pairs * ((32 + len(pairs) - 1) // len(pairs)))[:32]
    rows = [n for n, _ in pairs] + [p for _, p in pairs]
    columns = [sum(1 << i for i, row in enumerate(rows) if row >> j & 1) for j in range(6)]
    roots = sorted({w for w in columns if 0 < w < 2 ** 64 - 1})
    return columns, roots


def build_proof(plan, terms, selected_samples, separate_slices, deep_slices):
    blocks = []
    serial = 0

    def visit(estimate, next_step, ts, f):
        nonlocal serial
        serial += 1
        name = f'bound{serial}'
        kind = next_step[0]
        if kind == 'vars':
            if estimate != 0:
                raise ValueError('The constant bound must be zero')
            proof = f'zero {f}'
        elif kind == 'core':
            local_terms, variables = next_step[1:]
            if tuple(local_terms) != ts:
                raise ValueError('The evaluated terminal function differs from its proof plan')
            if estimate == 0:
                proof = f'zero {f}'
            else:
                columns, roots = sample(ts, variables)
                if ts in selected_samples:
                    columns = selected_samples[ts]
                    roots = sorted({w for w in columns if 0 < w < 2 ** 64 - 1})
                slices = len(roots) * (len(roots) - 1) // 2
                input_proof = str(roots)
                close_slices = '(by intro i hi; interval_cases i <;> decide +kernel)'
                if separate_slices and estimate >= 8:
                    input_proof = f'{name}Roots'
                    blocks.append(f'def {input_proof} : List CoreSearch.W := {roots}\n')
                    names = [f'{name}Slice{i}' for i in range(slices)]
                    for i, lemma in enumerate(names):
                        if deep_slices and estimate >= 9:
                            operations = [f'{lemma}Op{j}' for j in range(4)]
                            for j, op_lemma in enumerate(operations):
                                blocks.append(f'''{LIMITS}lemma {op_lemma} :
    CoreSearch.replayOpSlice {estimate - 1} ({input_proof}.map BitVec.toNat) {i} {j} = false := by
  decide +kernel
''')
                            cases = '\n'.join(f'  · exact {op_lemma}' for op_lemma in operations)
                            blocks.append(f'''lemma {lemma} :
    CoreSearch.replaySlice {estimate - 1} ({input_proof}.map BitVec.toNat) {i} = false := by
  apply CoreSearch.replayOpSlices
  intro j hj
  interval_cases j
{cases}
''')
                        else:
                            blocks.append(f'''{LIMITS}lemma {lemma} :
    CoreSearch.replaySlice {estimate - 1} ({input_proof}.map BitVec.toNat) {i} = false := by
  decide +kernel
''')
                    close_slices = ('(by\n        intro i hi\n        interval_cases i\n'
                                    + '\n'.join(f'        · exact {lemma}' for lemma in names) + ')')
                proof = (f'CoreSearch.lower (n := {estimate - 1}) (f := {f}) {columns} {input_proof}\n'
                         '    (by decide +kernel) (by decide +kernel)\n'
                         '    (by unfold CoreSearch.Rep; decide +kernel)\n'
                         f'    (CoreSearch.replay_split (m := {slices})\n'
                         '      (by decide +kernel) (by decide +kernel)\n'
                         f'      {close_slices})')
        elif kind == 'one':
            pin, value, (child_lower, _, child) = next_step[1:]
            if child_lower + 1 != estimate:
                raise ValueError('Bad one-sided bound')
            bit = str(bool(value)).lower()
            child_name = f'{name}Child'
            blocks.append(f'def {child_name} : F := rs {pin} {bit} {f}\n')
            use = visit(child_lower, child, binary.pin(ts, pin, value), child_name)
            proof = f'one {pin} {bit} {conditions(ts, pin, value)} {use}'
        elif kind == 'two':
            pin, (lower0, _, step0), (lower1, _, step1) = next_step[1:]
            common = min(lower0, lower1)
            if common + 2 != estimate:
                raise ValueError('Bad two-sided bound')
            children = []
            for bit, cost, step in ((0, lower0, step0), (1, lower1, step1)):
                child_name = f'{name}Child{bit}'
                lean_bool = str(bool(bit)).lower()
                blocks.append(f'def {child_name} : F := rs {pin} {lean_bool} {f}\n')
                use = visit(cost, step, binary.pin(ts, pin, bit), child_name)
                if cost > common:
                    use = f'(weaker (n := {common}) (by decide) {use})'
                children.append(use)
            proof = (f'two {pin} {conditions(ts, pin, 0)} {conditions(ts, pin, 1)}\n'
                     f'    {children[0]} {children[1]}')
        else:
            raise ValueError(f'Unknown proof rule {kind}')
        blocks.append(f'{LIMITS}theorem {name} : Low {estimate} {f} :=\n  {proof}\n')
        return name

    root = visit(plan['binary'], plan['proof'], tuple(terms), 'target')
    return '\n'.join(blocks), root


def prune_repeated_wires(source):
    for definition, operand, tail in (('def dispatch', '(ops a b)', 'def optimized'),
                                      ('private def natDispatch', '(natOps a b)', 'private def natOptimized')):
        start = source.index(f'\n{definition} ')
        end = source.index(f'\n{tail} ', start)
        block = source[start:end]
        line = f'  {operand}.any fun w =>\n'
        head, rest = block.split(line)
        guarded = '    bif ((a :: b :: r).any (fun q => q == w)) then false else\n'
        source = source[:start] + head + line + guarded + '\n'.join(
            '  ' + s if s else s for s in rest.split('\n')) + source[end:]
    source = source.replace('(hz : z ∈ basicOps a b) (hk : kept ∈ keepChoices a b r)\n',
                            '(hz : z ∈ basicOps a b) (hnew : z ∉ a :: b :: r) (hk : kept ∈ keepChoices a b r)\n', 1)
    source = source.replace('  refine ⟨z, List.mem_toFinset.mp hz, ?_⟩\n  simp [keepChoices] at hk', '''  refine ⟨z, List.mem_toFinset.mp hz, ?_⟩
  have old : ((a :: b :: r).any fun q => q == z) = false := by
    apply Bool.eq_false_iff.mpr
    intro entry
    obtain ⟨q, mem, same⟩ := List.any_eq_true.mp entry
    exact hnew ((beq_iff_eq.mp same) ▸ mem)
  simp only [old, Bool.cond_false]
  simp [keepChoices] at hk''', 1)
    marker = '        apply dispatch_complete (k := k) (extra := extra) (optimized k) hop hk'
    source = source.replace(marker, '''        have hnew : z ∉ a :: b :: r := by
          intro hz
          exact hout (List.mem_toFinset.mpr (perm.mem_iff.mpr hz))
        apply dispatch_complete (k := k) (extra := extra) (optimized k) hop hnew hk''', 1)
    return source.replace('simp only [Function.comp_apply, natSep_eq, natCuts_eq,',
                          'simp only [Function.comp_def, List.any_cons, List.any_map, natSep_eq, natCuts_eq,', 1)


def split_operations(source):
    start = source.index('\nprivate def natDispatch ')
    end = source.index('\nprivate def natOptimized ', start)
    block = source[start:end]
    header, body = block.split(' :=\n', 1)
    _, test = body.split('  (natOps a b).any fun w =>\n', 1)
    let_and_test = '  let base := natCuts r\n' + '\n'.join(s[2:] if s else s for s in test.split('\n'))
    op_header = header.replace('natDispatch ', 'natDispatchOp ').replace('(a b : Nat) (r : List Nat)',
                                                                       '(a b : Nat) (r : List Nat) (w : Nat)')
    enumerator = header + ' :=\n  (natOps a b).any (natDispatchOp extra next a b r)\n'
    source = source[:start] + op_header + ' :=\n' + let_and_test + '\n' + enumerator + source[end:]
    source = source.replace('simp only [Function.comp_def, List.any_cons, List.any_map, natSep_eq,',
                            'simp only [natDispatchOp, Function.comp_def, List.any_cons, List.any_map, natSep_eq,', 1)
    return source.replace('\ndef columnBit ', OP_SLICES + '\ndef columnBit ', 1)


def render(plan, row, prune, selected_samples, separate_slices, deep_slices):
    unit = plan['id']
    number = re.fullmatch(r'L-meta-([0-9]+)', unit)[1]
    ns = f'PEqualNP.Outside.L_meta_{number}'
    if row['id'] != unit or row['module'] != ns or row['imports'] != ['PEqualNP.Defs']:
        raise ValueError('Lease does not match the target namespace and basis')
    hi, lo = divmod(plan['table'], 2 ** 32)
    value = f'{hi} * 2 ^ 32 + {lo}'
    statement = row['statement']
    if statement.count(value) != 2 or statement.count('Fin 6 → Bool') != 2:
        raise ValueError('Lease does not match the computed truth table')
    if re.search(r'\b(?:axiom|theorem|namespace|import|unsafe|sorry|run_cmd)\b', statement):
        raise ValueError('Unexpected syntax in Desk statement')
    source = REFERENCE.read_text().split('\nend CoreSearch\n', 1)[0] + '\nend CoreSearch\n'
    source = source.replace('L_meta_34908_aux', 'L_meta_' + number + '_aux').replace('Fin 8', 'Fin 6')
    if prune:
        source = prune_repeated_wires(source)
    if deep_slices:
        source = split_operations(source)
    proof, root = build_proof(plan, plan['terms'], selected_samples, separate_slices, deep_slices)
    gates = ', '.join(f'⟨.{op}, [{a}, {b}]⟩' for op, a, b in plan['circuit'])
    size = len(plan['circuit'])
    if size > plan['binary'] + 1:
        raise ValueError('Circuit size does not match its binary-gate bound')
    return source + f'''
def target : F := fun x => Nat.testBit ({value}) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

theorem weaker {{n m : ℕ}} {{f : F}} (h : n ≤ m) (lower : Low m f) : Low n f :=
  fun k prog => h.trans (lower k prog)

{proof}

def witness : Circuit := ⟨[{gates}], {plan['output']}⟩

theorem witness_mono : Monotone2 witness := by
  simp [Monotone2, witness]

{LIMITS}theorem witness_eval : ∀ x : X, witness.eval (List.ofFn x) = target x := by
  decide +kernel

end {ns}_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity {ns}_aux in
theorem {ns} :
{statement} := by
  intro s fit
  change HasCircuitSize 6 target s at fit
  by_cases enough : {size} ≤ s
  · exact ⟨witness, witness_mono, enough, witness_eval⟩
  · obtain ⟨⟨gs, out⟩, legal, size_le, eval_eq⟩ := fit
    have hlegal : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2 := by
      simpa only [FanInTwo, Set.mem_insert_iff, Set.mem_singleton_iff] using legal
    have hs : gs.length ≤ {plan['binary']} := by
      change gs.length ≤ s at size_le
      omega
    have mono := all_not_not {root} gs out hlegal hs eval_eq
    refine ⟨⟨gs, out⟩, ?_, size_le, eval_eq⟩
    simpa only [Monotone2, Set.mem_insert_iff, Set.mem_singleton_iff] using mono
'''


def stage_proof(unit, receipt, source):
    document = json.loads(receipt)
    gap = document['gap']
    number = re.fullmatch(r'L-meta-([0-9]+)', unit)[1]
    path = f'lean/PEqualNP/Outside/L_meta_{number}.lean'
    module = f'PEqualNP.Outside.L_meta_{number}'
    if gap['id'] != unit or gap['file'] != path or gap['module'] != module:
        raise ValueError('The lease points to a different proof')
    if f"theorem {module} :\n{gap['statement']} := by\n" not in source:
        raise ValueError('The source declaration differs from the lease')
    expires = datetime.fromisoformat(document['lease']['expires_at'].replace('Z', '+00:00'))
    if expires <= datetime.now(timezone.utc):
        raise ValueError('Expired lease')
    repo = Path('pequalnp-proofs')
    with (repo / path).open('x') as proof_file:
        proof_file.write(source)
    state = repo / '.pnp' / f'{unit}.json'
    state.parent.mkdir(exist_ok=True)
    descriptor = os.open(state, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
    with os.fdopen(descriptor, 'wb') as meta:
        meta.write(receipt)
    state.chmod(0o600)


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('unit')
    cli.add_argument('solutions', type=Path)
    route = cli.add_mutually_exclusive_group(required=True)
    route.add_argument('--output', type=Path)
    route.add_argument('--stage', action='store_true')
    cli.add_argument('--pruned', action='store_true')
    cli.add_argument('--separate-slices', action='store_true')
    cli.add_argument('--deep-slices', action='store_true')
    cli.add_argument('--samples', type=Path)
    args = cli.parse_args()
    data = json.loads(args.solutions.read_bytes())
    plan = next(r for r in data if r['id'] == args.unit)
    receipt = (WORK / f'runs/{args.unit}.json').read_bytes()
    data = json.loads(receipt)
    row = data['gap']
    choices = json.loads(args.samples.read_bytes()) if args.samples else []
    samples = {tuple(item['terms']): item['columns'] for item in choices}
    result = render(plan, row, args.pruned or args.deep_slices, samples,
                    args.separate_slices or args.deep_slices, args.deep_slices)
    assert len(result.encode()) < 524288
    if args.stage:
        stage_proof(args.unit, receipt, result)
    else:
        args.output.write_text(result)
    print(args.unit, len(result.encode()), 'Lean bytes', flush=True)
