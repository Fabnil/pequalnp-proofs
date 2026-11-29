import json
from pathlib import Path

stage = Path(__file__).resolve().parent
run = stage.parents[1] / 'runs/L-meta-61135.json'
rule = json.loads(run.read_bytes())['gap']['statement']
order = [
    'Budget', 'Cycle', 'Clause', 'Places', 'Core', 'Listed', 'Recovery',
    'Construction', 'Fill', 'Glue', 'Compiler', 'Scan', 'Interface',
    'Init', 'Model', 'Tap', 'Plan', 'Compile',
]
parts = [
    (stage / f'{name}.lean').read_text().removeprefix('import PEqualNP.Defs\n').strip() + '\n'
    for name in order
]
body = ''' := by
  intro v m hv U L
  dsimp only
  intro f hs
  intro g
  exact ⟨PEqualNP.Outside.L_meta_61135.lists_to_bits,
    PEqualNP.Outside.L_meta_61135.bits_to_lists hv hs⟩
'''
main = 'theorem PEqualNP.Outside.L_meta_61135 :\n  ' + rule.replace('\n','\n  ')+body
bundle = 'import PEqualNP.Defs\n\n'+'\n'.join(parts)+'\n'+main
(stage.parent/'L_meta_61135.lean').write_text(bundle)
(stage/'Audit.lean').write_text(bundle+'\n#print axioms PEqualNP.Outside.L_meta_61135\n')
