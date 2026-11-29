import json
from pathlib import Path

stage = Path(__file__).resolve().parent
run = stage.parents[1] / 'runs/L-meta-61134.json'
rule = json.loads(run.read_bytes())['gap']['statement']
parts = [
    (stage / f'{name}.lean').read_text().removeprefix('import PEqualNP.Defs\n').strip() + '\n'
    for name in ['Budget','Cycle','Clause','Core','Listed','Recovery','Construction','Fill','Glue']
]
body = ''' := by
  intro v m hv U L
  dsimp only
  refine ⟨PEqualNP.Outside.L_meta_61134.Budget.card_bound v m hv U L, ?_⟩
  intro X Y
  exact PEqualNP.Outside.L_meta_61134.Core.count_solutions hv U L X Y
'''
main = 'theorem PEqualNP.Outside.L_meta_61134 :\n  ' + rule.replace('\n', '\n  ') + body
bundle = 'import PEqualNP.Defs\n\n' + '\n'.join(parts) + '\n' + main
(stage.parent / 'L_meta_61134.lean').write_text(bundle)
(stage / 'Audit.lean').write_text(bundle + '\n#print axioms PEqualNP.Outside.L_meta_61134\n')
