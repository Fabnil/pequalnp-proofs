import json
from pathlib import Path
stage = Path(__file__).resolve().parent
source = stage.parents[1] / 'runs/L-lib-2729.json'
rule = json.loads(source.read_bytes())['gap']['statement']
imports = {'import PEqualNP.Defs'}
order = ['Base', 'Routes', 'Det', 'Unique', 'Build', 'Transport', 'Extract', 'Solve']
parts = []
for name in order:
    lines = (stage / f'{name}.lean').read_text().splitlines()
    imports.update(line for line in lines if line.startswith('import '))
    parts.append('\n'.join(line for line in lines if not line.startswith('import ')).strip()+'\n')
footer = ''' := by
  intro l r u
  dsimp only
  intro G hG
  refine ⟨PEqualNP.Outside.L_lib_2729.Transport.matrix G, ?_⟩
  intro K _ S T b
  refine Iff.trans (PEqualNP.Outside.L_lib_2729.Solve.optimum (K:=K) (G:=G)
    (S:=S) (T:=T) (b:=b) hG.1 (fun _ _ h => PEqualNP.Outside.L_lib_2729.Extract.extract hG.1 h)) ?_
  constructor
  · rintro ⟨F,hF,hR,hcost⟩
    exact ⟨F,hF,(PEqualNP.Outside.L_lib_2729.Solve.route_literal F S T).2 hR,hcost⟩
  · rintro ⟨F,hF,hR,hcost⟩
    exact ⟨F,hF,(PEqualNP.Outside.L_lib_2729.Solve.route_literal F S T).1 hR,hcost⟩
'''
top = 'theorem PEqualNP.Outside.L_lib_2729 :\n  ' + rule.replace('\n','\n  ') + footer
bundle = '\n'.join(sorted(imports)) + '\n\n' + '\n'.join(parts) + '\n' + top
(stage.parent/'L_lib_2729.lean').write_text(bundle)
(stage/'Audit.lean').write_text(bundle+'\n#print axioms PEqualNP.Outside.L_lib_2729\n')
