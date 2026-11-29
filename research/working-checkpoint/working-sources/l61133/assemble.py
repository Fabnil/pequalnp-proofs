"""Assemble the checked restriction and the specialized signed-gate search."""
import json
from pathlib import Path

stage = Path('.pnp-local/tmp/l61133')
module = 'PEqualNP.Outside.L_meta_61133'
bridge = (stage / 'Bridge4.lean').read_text()
imports, bridge = bridge.split(f'namespace {module}\n', 1)
restriction, bridge = bridge.split('private theorem rowsBound', 1)
pairs, bridge = ('private theorem rowPair' + bridge.split('private theorem rowPair', 1)[1]).split('theorem finish', 1)
finish = bridge.split('  have lower :=', 1)[0].replace(' (hU : ¬ FormulaSat (LinkN.enc2 4 7 target rows))', '')
finish += '  exact noSmallRestricted (restrictFirst C) (restrict_fan C hFan) (by rwa [restrict_size]) ev\n'
not_proof = (stage / 'ExistsNot.lean').read_text().split(f'namespace {module}\n', 1)[1].split(f'end {module}\n', 1)[0]
signed = (stage / 'SignedSearch.lean').read_text().split(f'namespace {module}.SignedSearch\n', 1)[1].replace(f'end {module}.SignedSearch', 'end SignedSearch')
signed = signed.replace('simp only [hnot, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel_left]', 'simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left]')
signed = signed.replace('simp [sepP, i.isLt, differsP, Nat.add_comm, bx]', 'simp [sepP, i.isLt, differsP, bx]')
proof = (stage / 'CombineProof.txt').read_text()
claim = json.loads(Path('.pnp-local/runs/L-meta-61133.json').read_text())['gap']
assert claim['module'] == module
assert claim['file'] == 'lean/PEqualNP/Outside/L_meta_61133.lean'
assert all(f'import {name}\n' in imports for name in claim['imports'])
source = (imports + f'namespace {module}\n' + restriction + pairs + not_proof
          + '\n-- Signed search and soundness adapted from L-meta-10638.\nnamespace SignedSearch\n'
          + signed + proof + '\ntheorem finish' + finish + f'\nend {module}\n\n'
          + f'theorem {module} :\n    {claim["statement"]} :=\n  {module}.finish\n')
assert len(source.encode()) < 512 * 1024
Path('.pnp-local/tmp/L_meta_61133.lean').write_text(source)
(stage / 'Audit.lean').write_text(source + f'\n#print axioms {module}\n')
print('Proof bytes:', len(source.encode()))
