import json
from pathlib import Path
import re
import sys

import make_induced_graph_proof as template


def donor_source(minor, module):
    stem = minor['file']
    theorem = minor['theorem']
    if (stem, theorem) not in {
        ('L_meta_34780', 'baseLowerFromL_meta_10622'),
        ('L_meta_35596', 'baseLowerFromL_meta_10632'),
    }:
        return original_donor_source(minor, module)

    source = (template.OUTSIDE / f'{stem}.lean').read_text()
    anchor = f'namespace PEqualNP.Outside.{stem}\n'
    prefix, base = source.split(anchor, 1)
    body, _ = base.split('\nend Base\n', 1)
    pattern = rf'^theorem {theorem} .*HasCircuitSize 7 \(fun x : Fin 7 → Bool => (.*)\) t\) : (\d+) ≤ t'
    match = re.search(pattern, body, re.M)
    assert match is not None and int(match[2]) == minor['bound']
    imports = prefix.strip()
    assert imports == 'import PEqualNP.Defs'
    proof = f'namespace {stem}\n{body.strip()}\n\nend Base\nend {stem}'
    return imports, proof, match[1], f'{stem}.Base.{theorem}'


def main():
    unit = sys.argv[1]
    folder = Path(__file__).parent
    found = next(row for row in json.loads((folder / 'exact-witnesses.json').read_text()) if row['id'] == unit)
    gap = json.loads((folder / f'row-{unit}.json').read_text())['gaps'][0]
    expected_module = 'PEqualNP.Outside.' + unit.replace('-', '_')
    assert gap['id'] == unit and gap['module'] == expected_module
    assert gap['imports'] == ['PEqualNP.Defs']

    statement = gap['statement'].strip()
    assert statement.startswith('∀ (gates :') and not re.search(r'\b(?:import|namespace|theorem|axiom|unsafe)\b', statement)
    raw = re.search(r'\[([\d, ]+)\] : List ℕ', statement)[1]
    indices = list(map(int, raw.split(',')))
    assert sorted(sorted(pair) for pair in zip(indices[::2], indices[1::2])) == sorted(found['edges'])

    code = template.render(found, gap, statement, raw)
    assert len(code.encode()) < 524288
    destination = folder / Path(gap['file']).name
    destination.write_text(code)
    print(destination, len(code.encode()), 'bytes')


original_donor_source = template.donor_source
template.donor_source = donor_source

if __name__ == '__main__':
    main()
