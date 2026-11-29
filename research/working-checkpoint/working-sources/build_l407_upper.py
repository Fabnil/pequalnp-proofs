from pathlib import Path


sources = ['SmoothClauseSearch.lean', 'ClauseSearchUpper.lean', 'ClauseSearchProgram.lean',
           'ClauseSearchScanner.lean', 'ClauseSearchRealize.lean', 'ClauseSearchBudget.lean']
destination = Path('.pnp-local/tmp/CheckClauseSearchUpper.lean')
imports = []
bodies = []
for name in sources:
    lines = (Path('research') / name).read_text().splitlines()
    for line in lines:
        if line.startswith('import ') and line not in imports:
            imports.append(line)
    bodies.append('\n'.join(line.rstrip() for line in lines if not line.startswith('import ')).strip())
destination.write_text('\n'.join(imports) + '\n\n' + '\n\n'.join(bodies) + '\n')
