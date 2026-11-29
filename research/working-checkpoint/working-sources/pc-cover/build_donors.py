from pathlib import Path
import subprocess
import sys

source = Path.cwd()
library = source / '.lake/build/lib/lean'
required = ('PEqualNP.ProofComplexity.L043', 'PEqualNP.ProofComplexity.L046',
            'PEqualNP.ProofComplexity.Helpers.ThreeCnf')
seen: set[str] = set()

def build(module: str):
    if module in seen or not module.startswith('PEqualNP.'):
        return
    seen.add(module)
    relative = Path(*module.split('.'))
    olean = library / relative.with_suffix('.olean')
    if olean.is_file():
        return
    lean = relative.with_suffix('.lean')
    for line in lean.read_text().splitlines():
        if line.startswith('import '):
            build(line.split()[1])
    olean.parent.mkdir(exist_ok=True, parents=True)
    print(module, flush=True)
    subprocess.run(['lean', '-j1', '-M8300', '-o', str(olean), str(lean)], check=True)

for name in sys.argv[1:] or required:
    build(name)
