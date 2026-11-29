import json
from pathlib import Path
import runpy


temp = Path('.pnp-local/tmp')
runpy.run_path(str(temp / 'build_l407_lower.py'))
lower = (temp / 'CheckClauseSearchDeskLower.lean').read_text().splitlines()
sources = ['ClauseSearchUpper.lean', 'ClauseSearchProgram.lean', 'ClauseSearchScanner.lean',
           'ClauseSearchRealize.lean', 'ClauseSearchBudget.lean', 'L_pcx_407_complete.lean']
imports = [line for line in lower if line.startswith('import ')]
parts = [lower] + [(Path('research') / name).read_text().splitlines() for name in sources]
bodies = ['\n'.join(line.rstrip() for line in lines if not line.startswith(('import ', '#print '))).strip()
          for lines in parts]
bodies[0] = (bodies[0]
             .replace('have ht : #t ≤', 'have ht : t.card ≤')
             .replace('#{σ ∈ S | f σ = g}', '(S.filter fun σ => f σ = g).card')
             .replace('calc #S ≤', 'calc S.card ≤')
             .replace('(Fintype.card α - T.card).factorial * #t', '(Fintype.card α - T.card).factorial * t.card')
             .replace('← Finsupp.single_add,\n          add_comm 1 n]', '← Finsupp.single_add, add_comm 1 n]'))
row = json.loads(Path('.pnp-local/public/row-L-pcx-407.after-8101.json').read_text())['gaps'][0]
assert row['id'] == 'L-pcx-407'
namespace = row['module']
source = ('\n'.join(imports) + f'\n\nnamespace {namespace}\n\n'
          'open PEqualNP.ProofComplexity\n\n' + '\n\n'.join(bodies)
          + f'\n\nend {namespace}\n\ntheorem {namespace} : ' + row['statement']
          + f' :=\n  {namespace}.ClauseSearchComplete.complete\n')
(temp / 'L_pcx_407.ready.lean').write_text(source)
(temp / 'CheckL_pcx_407.lean').write_text(source + f'\n#print axioms {namespace}\n')
