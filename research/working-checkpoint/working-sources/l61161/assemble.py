import json
from pathlib import Path
stage = Path(__file__).resolve().parent
source = stage.parents[1] / 'runs/L-meta-61161.json'
rule = json.loads(source.read_bytes())['gap']['statement']
imports = {'import PEqualNP.Defs'}
order = ['Base', 'Grid', 'Normalize', 'Recurrence', 'Collapsed', 'Classification']
parts = []
for name in order:
    lines = (stage / f'{name}.lean').read_text().splitlines()
    imports.update(line for line in lines if line.startswith('import '))
    parts.append('\n'.join(line for line in lines if not line.startswith('import ')).strip()+'\n')
footer = ''' := by
  intro n r M hM
  dsimp only
  intro D E hD hE hd he
  have proof := PEqualNP.Outside.L_meta_61161.Classification.classify r M hM hD hE hd he
  simp only [PEqualNP.Outside.L_meta_61161.Base.cofactor, PEqualNP.Outside.L_meta_61161.Base.raw,
    PEqualNP.Outside.L_meta_61161.Base.avoid, PEqualNP.Outside.L_meta_61161.Classification.conclusion,
    PEqualNP.Outside.L_meta_61161.Base.rows, PEqualNP.Outside.L_meta_61161.Base.cols] at proof
  convert proof using 1 <;> congr
  apply iff_of_eq
  have same_ite (p q : Prop) (d : Decidable p) (e : Decidable q)
      (x x' y y' : Prop) (hp : p = q) (hx : x = x') (hy : y = y') :
      @ite Prop p d x y = @ite Prop q e x' y' := by
    subst q
    rw [hx, hy, Subsingleton.elim d e]
  refine same_ite _ _ _ _ _ _ _ _ ?_ ?_ ?_
  · congr
  · rfl
  · refine same_ite _ _ _ _ _ _ _ _ ?_ ?_ ?_
    · congr
    · congr <;> (funext x y; exact Subsingleton.elim _ _)
    · rfl
'''
top = 'theorem PEqualNP.Outside.L_meta_61161 :\n  ' + rule.replace('\n','\n  ') + footer
bundle = '\n'.join(sorted(imports)) + '\n\n' + '\n'.join(parts) + '\n' + top
(stage.parent/'L_meta_61161.lean').write_text(bundle)
(stage/'Audit.lean').write_text(bundle+'\n#print axioms PEqualNP.Outside.L_meta_61161\n')
