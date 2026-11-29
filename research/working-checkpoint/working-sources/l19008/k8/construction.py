"""Generate pair-incompatibility witnesses for the surviving eight-term stocks."""
import json
from pathlib import Path


STAGE = Path(__file__).resolve().parent
RAW = (2147418115, 663661903884, 34144976944, 728266375360, 21653750532,
       103293914128, 26322415680, 344922804352, 414195942664, 581968119809,
       1065151898146)
SIGNATURE = [0]
for value in RAW:
    SIGNATURE.extend(word | value for word in SIGNATURE.copy())
A = 1 << 40
B = 1 << 41
NEG = A - (1 << 16)
TARGET = (1 << 17) - 1


def bits(word):
    while word:
        bit = word & -word
        yield bit.bit_length() - 1
        word ^= bit


def count(word):
    return bin(word).count('1')


def terms(words):
    return sorted({(u & v & 65535) | ((1 << 16) if (u | v) & (A | B) == (A | B) else 0)
                   for i, u in enumerate(words) for v in words[:i + 1] if not u & v & NEG} - {0})


def incompatibility_witness(masks):
    incompatible = [TARGET ^ (1 << i) for i in range(17)]
    for word in masks:
        for i in bits(word):
            incompatible[i] &= ~word

    def choose(active, left):
        if left == 0:
            return 0
        while count(active) >= left:
            bit = active & -active
            active ^= bit
            tail = choose(active & incompatible[bit.bit_length() - 1], left - 1)
            if tail is not None:
                return bit | tail
        return None

    return choose(TARGET, 9)


def coverage_case(outer):
    p, *descriptor = outer
    stock = [*RAW, *map(SIGNATURE.__getitem__, descriptor[:p])]
    a, b, c, d = map(SIGNATURE.__getitem__, descriptor[p:])
    stock.extend(((a & b) | A, (c & d) | B))
    swaps = [0]
    if p == 3:
        swaps.extend(sorted({stock[i] | stock[j] for i in range(len(stock) - 2, len(stock))
                             for j in range(i)} - set(stock)))
    clues = []
    for extension in swaps:
        words = stock + ([extension] if extension else [])
        masks = terms(words)
        witnesses = incompatibility_witness(masks)
        if witnesses is not None:
            assert count(witnesses) == 9 and all(count(word & witnesses) <= 1 for word in masks)
        clues.append(dict(extension=extension, witness=witnesses, terms=None if witnesses is not None else masks))
    return dict(pure=descriptor[:p], dirty=descriptor[p:], cases=clues)


if __name__ == '__main__':
    data = [coverage_case(list(map(int, line.split()[1:]))) for line in (STAGE / 'rows.txt').read_text().splitlines()
            if line.startswith('ROW ')]
    cases = [case for row in data for case in row['cases']]
    (STAGE / 'case-certificates.json').write_text(json.dumps(data) + '\n')
    print('outer', len(data), 'stocks', len(cases), 'pair witnesses', sum(c['witness'] is not None for c in cases),
          'residual', sum(c['witness'] is None for c in cases))
