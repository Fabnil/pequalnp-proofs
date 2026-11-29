from pathlib import Path

workspace = Path(__file__).resolve().parents[2]
scratch = workspace / '.pnp-local/tmp'
projection = (scratch / 'L9471PositiveUnit.lean').read_text()
budget = (scratch / 'PhpRestrictionBudget.lean').read_text()

def split_source(text):
    lines = text.splitlines()
    imports = [l for l in lines if l.startswith('import ')]
    body = '\n'.join(l for l in lines if not l.startswith(('import ', '#print axioms'))).strip()
    return imports, body

projection_imports, projection = split_source(projection)
budget_imports, budget = split_source(budget)
budget = budget.replace('abbrev Cell := Fin 6 × Fin 5',
                        'open PnpResearch.RupPositiveUnit (fixed hit)\n\nabbrev Cell := Fin 6 × Fin 5', 1)
begin = budget.index('/-- The restriction places')
end = budget.index('def falsifyingPlacements', begin)
budget = budget[:begin] + budget[end:]

header = '''
/-
The first positive unit of a RUP run for PHP(6,5)

The smaller-grid premise is the semantic lower bound of seven steps for
PHP(5,4). It follows from the lemmas countHits and wideRun in the accepted
L-meta-9237 proof. These are stronger than the final lower bound on actual
RUP runs because they use only admissibility with respect to stable
partial assignments.

With the existing L-meta-9237 source available, the premise can be
discharged as follows in a module that has both results in scope.

  intro cs sem empty
  by_contra! short
  have counts := PEqualNP.Outside.L_meta_9237.countHits sem empty (by omega)
  have impossible := PEqualNP.Outside.L_meta_9237.wideRun sem counts ∅ empty
  simpa using impossible

The definitions of semantic in the two modules are definitionally equal.
-/
'''.strip()

combine = '''
namespace PnpResearch.PhpRestrictionBudget

open PEqualNP.ProofComplexity PEqualNP.Search
open PnpResearch.RupPositiveUnit (SmallerLowerBound countHits_before_positive_unit)

theorem weight_before_positive_unit (lowerSmall : SmallerLowerBound) {u : Cell}
    {older : List (Clause Cell)} (run : IsRUPRun (PHP 6 5) ({(u, true)} :: older)) :
    (older.map (negativeWeight u)).sum ≤ 9 * (older.length + 1 - 7) := by
  apply weighted_history_bound
  intro q kills
  have lower := countHits_before_positive_unit lowerSmall run kills
  omega

/-- If the first positive unit is learned at step eight, at most four earlier clauses
contain a negative literal. -/
theorem negative_history_at_eighth (lowerSmall : SmallerLowerBound) {u : Cell}
    {older : List (Clause Cell)} (run : IsRUPRun (PHP 6 5) ({(u, true)} :: older))
    (eighth : older.length = 7) : older.countP hasNegative ≤ 4 := by
  have bound : 2 * older.countP hasNegative ≤ 9 * (older.length + 1 - 7) := by
    apply negative_history_bound
    intro q kills
    have lower := countHits_before_positive_unit lowerSmall run kills
    omega
  omega

end PnpResearch.PhpRestrictionBudget
'''.strip()

parts = ['\n'.join(dict.fromkeys(projection_imports + budget_imports)), header, projection, budget, combine]
targets = [
    'PnpResearch.RupPositiveUnit.positive_unit_after_seven',
    'PnpResearch.RupPositiveUnit.countHits_before_positive_unit',
    'PnpResearch.PhpRestrictionBudget.weight_before_positive_unit',
    'PnpResearch.PhpRestrictionBudget.negative_history_at_eighth',
]
extra = scratch / 'L9471NoNegativeTarget.inc'
if extra.exists():
    parts.append(extra.read_text().strip())
    targets.append('PnpResearch.RupPositiveUnit.no_negative_target_before_eighth_positive_unit')

source = '\n\n'.join(parts) + '\n'
(workspace / 'research/PHP65PositiveUnit.lean').write_text(source)
(scratch / 'PHP65PositiveUnitAudit.lean').write_text(
    source + '\n' + '\n'.join('#print axioms ' + n for n in targets) + '\n')
