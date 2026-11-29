import json
from pathlib import Path

stage = Path(__file__).resolve().parent
run = stage.parents[1] / 'runs/L-meta-61144.json'
rule = json.loads(run.read_bytes())['gap']['statement']
headers = {
    'import PEqualNP.Defs',
    'import Mathlib.Combinatorics.SimpleGraph.Bipartite',
    'import Mathlib.Combinatorics.SimpleGraph.Girth',
    'import Mathlib.Combinatorics.SimpleGraph.Hall',
    'import Mathlib.Combinatorics.SimpleGraph.Metric',
}
order = [
    'Ball', 'Rewire', 'Existence', 'Colors', 'Component', 'Labels',
    'Board', 'Tape', 'Spectrum', 'Geometry', 'Transfer',
]
parts = []
for name in order:
    source = (stage / f'{name}.lean').read_text()
    lines = []
    for line in source.splitlines():
        if line.startswith('import '):
            headers.add(line)
        else:
            lines.append(line)
    parts.append('\n'.join(lines).strip() + '\n')

body = ''' := by
  intro g hg
  dsimp only
  obtain ⟨s,hs,hsize,G,e,girth,conn,adj,ed⟩ :=
    PEqualNP.Outside.L_meta_61144.Transfer.model g hg
  refine ⟨s,hs,hsize,PEqualNP.Outside.L_meta_61144.Board.B e,
    PEqualNP.Outside.L_meta_61144.Board.P (s:=s),
    PEqualNP.Outside.L_meta_61144.Board.Q e,?_⟩
  try dsimp only
  obtain ⟨hB,hP,hQ,hdis,hUnion,hRange,hDegree,hPorts⟩ :=
    PEqualNP.Outside.L_meta_61144.Board.exact_counts hs e ed
  refine ⟨hB,hP,hQ,hdis,hUnion,hRange,hDegree,?_,hPorts,?_,?_⟩
  · exact PEqualNP.Outside.L_meta_61144.Spectrum.exact_iff_raw hs e ed conn adj
  · exact PEqualNP.Outside.L_meta_61144.Geometry.long hs e ed adj girth
  · exact PEqualNP.Outside.L_meta_61144.Geometry.far hs e ed adj girth
'''
main = 'theorem PEqualNP.Outside.L_meta_61144 :\n  ' + rule.replace('\n','\n  ') + body
bundle = '\n'.join(sorted(headers)) + '\n\n' + '\n'.join(parts) + '\n' + main
(stage.parent/'L_meta_61144.lean').write_text(bundle)
(stage/'Audit.lean').write_text(bundle+'\n#print axioms PEqualNP.Outside.L_meta_61144\n')
