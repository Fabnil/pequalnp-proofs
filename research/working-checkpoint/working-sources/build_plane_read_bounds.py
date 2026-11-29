from pathlib import Path


sources = (
    'pequalnp-proofs/lean/PEqualNP/Outside/L_meta_8097.lean',
    'research/PlaneCoverReadSets.lean',
    'research/AndCountCover.lean',
    'research/PlaneMixedReadBounds.lean',
)
sections = []
for name in sources:
    lines = Path(name).read_text().splitlines()
    sections.append('\n'.join(line.rstrip() for line in lines if not line.startswith(('import ', '#print '))).strip())

header = 'import PEqualNP.Defs\n\n-- Uses the accepted cover representation of L-meta-8097.\n\n'
source = header + '\n\n'.join(sections) + '\n'
path = Path('.pnp-local/tmp')
(path / 'PlaneMixedReadBounds.ready.lean').write_text(source)
theorems = ('twiceOnMixedSide', 'secondSideAtTwoReads', 'fourMixedSides')
checks = ''.join(f'#print axioms PlaneMixedReadBounds.{name}\n' for name in theorems)
(path / 'CheckPlaneMixedReadBounds.lean').write_text(source + '\n' + checks)
