from pathlib import Path


paths = (
    'pequalnp-proofs/lean/PEqualNP/Outside/L_meta_8097.lean',
    'pequalnp-proofs/lean/PEqualNP/Outside/L_meta_8099.lean',
    'research/PlaneCoverReadSets.lean',
    'research/AndCountCover.lean',
    'research/PlaneMixedReadBounds.lean',
    'research/AndCountTransfer.lean',
    'research/PlaneDoubleMixed.lean',
)
parts = []
for name in paths:
    lines = Path(name).read_text().splitlines()
    parts.append('\n'.join(line.rstrip() for line in lines if not line.startswith(('import ', '#print '))).strip())

header = 'import PEqualNP.Defs\n\n-- Uses the accepted project proofs L-meta-8097 and L-meta-8099.\n\n'
source = header + '\n\n'.join(parts) + '\n'
root = Path('.pnp-local/tmp')
(root / 'PlaneDoubleMixed.ready.lean').write_text(source)
theorems = ('AndCountTransfer.forcedOperand', 'AndCountTransfer.rectangleForSharedGate',
            'PlaneDoubleMixed.shortSecondOperand')
checks = ''.join(f'#print axioms {theorem}\n' for theorem in theorems)
(root / 'CheckPlaneDoubleMixed.lean').write_text(source + '\n' + checks)
