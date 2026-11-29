"""Extract the short gate lists from proofs newly accepted on upstream main."""

import argparse
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryFile


WORK = Path('.pnp-local')
OUTSIDE = 'lean/PEqualNP/Outside'
INPUTS = [sum(1 << row for row in range(64) if row >> i & 1) for i in range(6)]
CIRCUIT = re.compile(rb'\bdef\s+[^\s:]+\s*:\s*(?:[\w.]+\.)?Circuit\s*:=\s*'
                     + '⟨'.encode() + rb'\s*\[(.*?)\],\s*(\d+)\s*' + '⟩'.encode(), re.S)
GATE = re.compile('⟨'.encode() + rb'(?:\.|(?:[\w.]+\.))?(and|or),\s*\[\s*(\d+)\s*,\s*(\d+)\s*\]'
                  + '⟩'.encode())


def read_donors(before, after):
    git = ['git', '-C', 'pequalnp-proofs', '-c', 'core.hooksPath=/dev/null']
    paths = subprocess.check_output(git + ['diff', '--name-only', '-z', '--diff-filter=A',
                                         before, after, '--', OUTSIDE]).split(b'\0')
    paths = [p for p in paths if re.fullmatch(rb'lean/PEqualNP/Outside/L_meta_\d+\.lean', p)]
    with TemporaryFile(dir=WORK / 'tmp') as queries:
        for path in paths:
            queries.write(after.encode() + b':' + path + b'\n')
        queries.seek(0)
        with subprocess.Popen(git + ['cat-file', '--batch'], stdin=queries, stdout=subprocess.PIPE) as reader:
            for path in paths:
                header = reader.stdout.readline().split()
                if len(header) != 3 or header[1] != b'blob':
                    raise ValueError('Expected an accepted Lean source blob')
                source = reader.stdout.read(int(header[2]))
                assert reader.stdout.read(1) == b'\n'
                if b'HasCircuitSize 6' not in source:
                    continue
                for gates, out in CIRCUIT.findall(source):
                    records = [(op.decode(), int(a), int(b)) for op, a, b in GATE.findall(gates)]
                    if not 1 <= len(records) <= 16 or GATE.sub(b'', gates).replace(b',', b'').strip():
                        continue
                    output = int(out)
                    if output >= 6 + len(records) or any(a >= 6+i or b >= 6+i for i, (_, a, b) in enumerate(records)):
                        continue
                    values = INPUTS[:]
                    for op, a, b in records:
                        values.append(values[a] & values[b] if op == 'and' else values[a] | values[b])
                    yield {'donor': Path(path.decode()).stem, 'circuit': records, 'output': output,
                           'table': values[output]}
            if reader.wait():
                raise RuntimeError('Could not read accepted Lean blobs')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('before')
    parser.add_argument('after')
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    unique = {}
    for donor in read_donors(args.before, args.after):
        unique.setdefault((tuple(donor['circuit']), donor['output']), donor)
    args.output.write_text(json.dumps(list(unique.values())) + '\n')
    print(f'{len(unique)} new short monotone circuits')


if __name__ == '__main__':
    main()
