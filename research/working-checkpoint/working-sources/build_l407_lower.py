from pathlib import Path


repo = Path('pequalnp-proofs/lean')
seen = set()
support = []


def gather(module):
    if module in seen or not module.startswith('PEqualNP.ProofComplexity.'):
        return
    seen.add(module)
    path = repo.joinpath(*module.split('.')).with_suffix('.lean')
    lines = path.read_text().splitlines()
    for line in lines:
        if line.startswith('import '):
            gather(line.split()[1])
    body = '\n'.join(line.rstrip() for line in lines if not line.startswith('import ')).strip()
    support.append(f'-- Accepted project source: {module}\n{body}')


for name in ('L043', 'L049'):
    gather(f'PEqualNP.ProofComplexity.{name}')

sources = [
    'SmoothClauseSearch.lean', 'ClauseSearchPC.lean', 'ClauseSearchCircuitCells.lean',
    'ClauseSearchAffineMass.lean', 'ClauseSearchLower.lean', 'ClauseSearchExpanderLower.lean',
]
imports = [
    'import Mathlib.Data.Fintype.CardEmbedding',
    'import Mathlib.Analysis.Complex.ExponentialBounds',
    'import Mathlib.Algebra.Order.Field.GeomSum',
    'import Mathlib.Algebra.MvPolynomial.NoZeroDivisors',
    'import Mathlib.Data.Finsupp.Encodable',
]
bodies = []
for name in sources:
    lines = (Path('research') / name).read_text().splitlines()
    for line in lines:
        if line.startswith('import ') and line not in imports:
            imports.append(line)
    bodies.append('\n'.join(line.rstrip() for line in lines if not line.startswith(('import ', '#print '))).strip())

destination = Path('.pnp-local/tmp/CheckClauseSearchDeskLower.lean')
destination.write_text('\n'.join(imports) + '\n\n' + '\n\n'.join(support + bodies) +
                       '\n\n#print axioms ClauseSearchExpanderLower.deskLowerHalf\n')
