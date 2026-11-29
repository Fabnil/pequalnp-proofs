from pathlib import Path


sources = (
    'pequalnp-proofs/lean/PEqualNP/Outside/L_meta_8097.lean',
    'research/PlaneCoverReadSets.lean',
    'research/PlaneMatchingExtension.lean',
    'research/PlaneMatchingOperands.lean',
)
imports = 'import PEqualNP.Defs\nimport Mathlib.Combinatorics.Hall.Finite\n\n'
parts = []
for name in sources:
    lines = Path(name).read_text().splitlines()
    parts.append('\n'.join(s.rstrip() for s in lines if not s.startswith(('import ', '#print '))).strip())

text = imports + '-- Uses the accepted cover representation of L-meta-8097.\n\n' + '\n\n'.join(parts) + '\n'
root = Path('.pnp-local/tmp')
(root / 'PlaneMatchingOperands.ready.lean').write_text(text)
theorems = ('PlaneMatchingExtension.smallSetExpansion', 'PlaneMatchingExtension.extendMatching',
            'PlaneMatchingOperands.tenMixedOperands', 'PlaneMatchingOperands.tenForCircuit')
checks = ''.join(f'#print axioms {theorem}\n' for theorem in theorems)
(root / 'CheckPlaneMatchingOperands.lean').write_text(text + '\n' + checks)
