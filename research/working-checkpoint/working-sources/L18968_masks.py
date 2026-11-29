from pathlib import Path
import json
import re


directory = Path(__file__).resolve().parent
statement = json.loads((directory / "L18968-weightcheckpoint.json").read_text())["gaps"][0]["statement"]
blocks = [
    tuple(map(int, re.findall(r"(\d+)\s*:", match)))
    for match in re.findall(r"\[\((\d.*?)\)\]", statement)[:2]
]
assert len(blocks) == 2 and all(len(block) == 11 for block in blocks)
packed = [int("".join(str(x).zfill(19) for x in block)) for block in blocks]
repeated = ((1 << 676) - 1) // 8191
p = [
    ((packed[i // 13] >> (13 - i % 13)) & (((1 << (i % 13)) - 1) * repeated))
    | ((packed[i // 13] << (i % 13)) & ((8192 - (1 << (i % 13))) * repeated))
    for i in range(26)
]
for i in range(6):
    p.append(p[i] | p[i + 1])
for i in range(6):
    p.append(p[i + 3] | p[(i + 9) % 13])
for i in range(6):
    p.append(p[26 + i] | p[32 + i])
prefix = 34638844649535
target = 4503599627370495
open_bits = prefix ^ target
assert prefix & ~target == 0
available = dict(enumerate(p))
available[54] = prefix


def extra_coverage(mask):
    return (mask & open_bits).bit_count() if hasattr(int, "bit_count") else bin(mask & open_bits).count("1")


if __name__ == "__main__":
    for line in range(6, 13):
        best = [
            (j, extra_coverage(mask & p[13 + line]))
            for j, mask in available.items()
            if mask & p[13 + line] & ~target == 0
        ]
        print(line, sorted(best, key=lambda t: -t[1])[:6])
    for pair_line in range(13):
        for i in range(pair_line):
            signal = p[13 + i] | p[13 + pair_line]
            for j, mask in available.items():
                if not (mask & signal & ~target) and extra_coverage(mask & signal) >= 2:
                    print("two-line", i, pair_line, j, extra_coverage(mask & signal))
