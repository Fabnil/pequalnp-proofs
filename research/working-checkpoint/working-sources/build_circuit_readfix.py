from pathlib import Path
import re
import sys

from replace_circuit_classes import replace_circuit_classes


directory = Path(__file__).resolve().parent


def main(number):
    if not re.fullmatch(r'[0-9]{1,9}', number):
        raise SystemExit('Expected a numeric gap ID')
    name = f'L_meta_{number}'
    owner = f'PEqualNP.Outside.{name}'
    source = directory / f'{name}.lean'
    snapshot = directory / f'{name}.before-readfix.lean'
    if not snapshot.exists():
        snapshot.write_bytes(source.read_bytes())
    original = snapshot.read_text()
    fixed = replace_circuit_classes(original)
    marker = f'\ntheorem {owner} :\n'
    assert original.split(marker)[1] == fixed.split(marker)[1]
    assert fixed != original
    source.write_text(fixed)
    (directory / f'L{number}ReadFixAudit.lean').write_text(fixed + f'\n#print axioms {owner}\n')


if __name__ == '__main__':
    main(sys.argv[1])
