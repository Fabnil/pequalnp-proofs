"""Build the standalone Lean proof from an accepted induced-subgraph bound."""

import argparse
import json
from pathlib import Path
import re


ROOT = Path(__file__).resolve().parents[2]
REPO = ROOT / 'pequalnp-proofs'
OUTSIDE = REPO / 'lean/PEqualNP/Outside'


def helper_source():
    lines = (OUTSIDE / 'L_meta_10788.lean').read_text().splitlines()
    gate_elimination = '\n'.join(lines[284:829])
    relabeling = '\n'.join(lines[1771:1850]).split('\ntheorem snoc_swap', 1)[0]
    assert gate_elimination.startswith('namespace CircuitHelpers\n')
    assert gate_elimination.endswith('end CircuitHelpers')
    assert relabeling.endswith('    exact this')
    return gate_elimination + '\n\n' + relabeling + '\nend CircuitHelpers.PermInputs'


def donor_source(minor, module):
    source = (OUTSIDE / (minor['file'] + '.lean')).read_text()
    imports = '\n'.join(line for line in source.splitlines() if line.startswith('import '))
    if 'import Mathlib' in imports.splitlines():
        imports = '''import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Image
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.List.Sublists
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Tauto
import Mathlib.Algebra.BigOperators.Intervals
import PEqualNP.Defs'''
    if minor['theorem'] == 'lower':
        stem = minor['file']
        original = 'PEqualNP.Outside.' + stem
        marker = re.escape(original)
        opening = re.search(r'^namespace ' + marker + r'\b', source, re.M)
        pattern = r'^theorem lower .*HasCircuitSize 7 \(fun x : Fin 7 → Bool => (.*)\) s\) : (\d+) ≤ s'
        match = re.search(pattern, source, re.M)
        assert opening and match and int(match[2]) == minor['bound']
        cutoff = re.search(r'^end ' + marker + r'$', source[match.end():], re.M)
        assert cutoff
        body = source[opening.start():match.end() + cutoff.end()]
        body = re.sub(r'^(namespace|end) ' + marker + r'\b', r'\1 ' + stem, body, flags=re.M)
        body = body.replace(original, f'{module}.{stem}')
        return imports, body, match[1], f'{stem}.lower'

    opening = re.search(r'^namespace PEqualNP\.Outside\.([A-Za-z0-9_]+)\n', source, re.M)
    assert opening
    anchor = opening[1]
    if minor['theorem'] == 'final_base':
        cutoff = re.search(r'^(?:set_option maxRecDepth [0-9]+ in\n)?theorem fn_eq', source, re.M).start()
        pattern = r'^theorem final_base : .*HasCircuitSize 7 \(fun x : Fin 7 → Bool => (.*)\) t → (\d+) ≤ t'
        reference = f'{anchor}.final_base'
    else:
        assert minor['theorem'] == 'baseLower'
        cutoff = re.search(r'^end Base$', source, re.M).end()
        pattern = r'^theorem baseLower .*HasCircuitSize 7 \(fun x : Fin 7 → Bool => (.*)\) t\) : (\d+) ≤ t'
        reference = f'{anchor}.Base.baseLower'
    match = re.search(pattern, source, re.M)
    assert match is not None and int(match[2]) == minor['bound']
    body = source[opening.end():cutoff].rstrip()
    return imports, f'namespace {anchor}\n{body}\nend {anchor}', match[1], reference


def data(unit, location=None):
    if location is None:
        location = ROOT / '.pnp-local/runs/exact-graph-witnesses.current.json'
    found = next(row for row in json.loads(location.read_text()) if row['id'] == unit)
    lease = ROOT / f'.pnp-local/runs/{unit}.json'
    gap = json.loads(lease.read_text())['gap']
    assert gap['id'] == unit and gap['module'] == 'PEqualNP.Outside.' + unit.replace('-', '_')
    assert gap['file'] == 'lean/PEqualNP/Outside/' + unit.replace('-', '_') + '.lean'
    statement = gap['statement'].strip()
    assert statement.startswith('∀ (gates :') and not re.search(r'\b(?:import|namespace|theorem|axiom|unsafe)\b', statement)
    raw = re.search(r'\[([\d, ]+)\] : List ℕ', statement)[1]
    indices = list(map(int, raw.split(',')))
    expected_edges = sorted(sorted(edge) for edge in zip(indices[::2], indices[1::2]))
    assert expected_edges == sorted(found['edges'])
    return found, lease, gap, statement, raw


def render(found, gap, statement, raw):
    module = gap['module']
    vertex = found['constrained'][0]
    minor = found['lowers'][str(vertex)]
    imports, proof, minor_expression, lemma = donor_source(minor, module)
    lower = minor['bound']
    perm = {v: i for i, v in enumerate(minor['mapping'])}
    perm[vertex] = 7
    key = ', '.join(str(perm[v]) for v in range(8))
    nb = next(perm[a if b == vertex else b] for a, b in found['edges'] if vertex in (a, b))
    terminal = 7 + found['witness_size']
    assert found['witness_size'] == lower + 1 == found['lower']
    terms = ' || '.join(f'(x {a} && x {b})' for a, b in found['edges'])
    gates = [f'⟨.{op}, [{a}, {b}]⟩' for op, a, b in found['witness']]
    code = ',\n   '.join(', '.join(gates[i:i + 4]) for i in range(0, len(gates), 4))
    a, b = minor['edges'][0]
    return f'''{imports}

namespace {module}

section Transfer
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

-- The restriction and input-renaming lemmas adapt accepted L-meta-10788.
{helper_source()}
end Transfer

-- Kernel certificate for the induced graph, from accepted {minor['file'].replace('_', '-')}.
{proof}

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def edgeFunction (x : Fin 8 → Bool) : Bool :=
  {terms}

def edgeList : List ℕ := [{raw}]

def deskFunction (x : Fin 8 → Bool) : Bool := decide (∃ i < edgeList.length / 2,
  (List.ofFn x).getD (edgeList.getD (2 * i) 0) false = true ∧
  (List.ofFn x).getD (edgeList.getD (2 * i + 1) 0) false = true)

def inputOrder : Fin 8 → Fin 8 := ![{key}]

def permuted (x : Fin 8 → Bool) : Bool := edgeFunction (x ∘ inputOrder)

theorem dependsOnLast : ∃ x : Fin 8 → Bool,
    permuted (Function.update x (Fin.last 7) (!x (Fin.last 7))) ≠ permuted x := by
  refine ⟨fun i => decide (i = {nb}), ?_⟩
  decide +kernel

theorem nonconstantAfterDeletion : ∃ x y : Fin 7 → Bool,
    permuted (Fin.snoc x false) ≠ permuted (Fin.snoc y false) := by
  refine ⟨fun i => decide (i = {a} ∨ i = {b}), fun _ => false, ?_⟩
  decide +kernel

def minorFunction (x : Fin 7 → Bool) : Bool := {minor_expression}

set_option maxRecDepth 12000 in
theorem cofactor : (fun x : Fin 7 → Bool => permuted (Fin.snoc x false)) = minorFunction := by
  apply funext
  decide +kernel

theorem lowerBound {{s : ℕ}} (fit : HasCircuitSize 8 edgeFunction s) : {lower + 1} ≤ s := by
  by_contra! small
  obtain ⟨C, legal, size, eval⟩ := fit
  have capped : HasCircuitSize 8 edgeFunction ({lower - 1} + 1) := ⟨C, legal, by omega, eval⟩
  have relabeled : HasCircuitSize 8 permuted ({lower - 1} + 1) :=
    CircuitHelpers.PermInputs.relabel_size inputOrder edgeFunction _ capped
  have restricted := CircuitHelpers.gate_elim 7 permuted false {lower - 1}
    dependsOnLast nonconstantAfterDeletion relabeled
  rw [cofactor] at restricted
  have contradiction := {lemma} {lower - 1} restricted
  omega

def witness : List Gate :=
  [{code}]

theorem witnessBasis : ∀ g ∈ witness, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2 := by
  simp [witness]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem targetMatches : ∀ x : Fin 8 → Bool, edgeFunction x = deskFunction x := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem witnessCorrect : ∀ x : Fin 8 → Bool,
    Circuit.eval ⟨witness, {terminal}⟩ (List.ofFn x) = deskFunction x := by
  decide +kernel

end {module}

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity {module} in
theorem {module} :
{statement} := by
  intro gates o basis _ eval
  have hit : HasCircuitSize 8 edgeFunction gates.length := by
    refine ⟨⟨gates, o⟩, ?_, le_rfl, ?_⟩
    · intro g hg
      exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using (basis g hg).1,
        (basis g hg).2⟩
    · intro x
      exact (eval x).trans (targetMatches x).symm
  have size := lowerBound hit
  exact ⟨witness, {terminal}, witnessBasis, size, witnessCorrect⟩
'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('unit')
    parser.add_argument('--witnesses', type=Path)
    args = parser.parse_args()
    found, lease, gap, statement, raw = data(args.unit, args.witnesses)
    destination = REPO / gap['file']
    code = render(found, gap, statement, raw)
    assert len(code.encode()) < 524288
    destination.write_text(code)
    (REPO / '.pnp' / lease.name).write_bytes(lease.read_bytes())
    print(destination)


if __name__ == '__main__':
    main()
