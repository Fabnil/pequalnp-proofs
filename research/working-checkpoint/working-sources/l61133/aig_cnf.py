"""Small CNF for five signed ANDs on the four-input singleton/pair promise."""
from itertools import combinations
from pathlib import Path
import sys

size = 5
num_raw = 4
rows = [1, 2, 3, 4, 5, 6, 8, 9, 10, 12]
polarity = int(sys.argv[1])
clauses = []

# Each gate selects a signed source on each side. A wire can be read twice.
def selector(gate, side, wire):
    return 1 + gate * 100 + side * 30 + wire


def signal(gate, slot, row):
    return 1 + gate * 100 + 60 + slot * 13 + row


def positive(wire, row):
    return (wire == 0 and False) or (0 < wire <= num_raw and (row & (1 << (wire - 1))) != 0)


for gate in range(size):
    source_bound = 2 * (1 + num_raw + gate)
    for side in range(2):
        options = [selector(gate, side, wire) for wire in range(source_bound)]
        clauses.append(options)
        clauses.extend([-a, -b] for a, b in combinations(options, 2))
        for source in range(source_bound):
            wire, sign = divmod(source, 2)
            select = selector(gate, side, source)
            for row in rows:
                read = signal(gate, side, row)
                if wire <= num_raw:
                    expected = positive(wire, row) ^ bool(sign)
                    clauses.append([-select, read if expected else -read])
                else:
                    value = signal(wire - (1 + num_raw), 2, row)
                    if sign:
                        value = -value
                    clauses.extend(([-select, -read, value], [-select, read, -value]))
    for left in range(source_bound):
        for right in range(left):
            clauses.append([-selector(gate, 0, left), -selector(gate, 1, right)])
    for row in rows:
        left, right, value = (signal(gate, i, row) for i in range(3))
        clauses.extend(([-value, left], [-value, right], [value, -left, -right]))

for row in rows:
    result = (row in (1, 2, 4, 8)) ^ bool(polarity)
    lit = signal(size - 1, 2, row)
    clauses.append([lit if result else -lit])

maximum = max(abs(lit) for clause in clauses for lit in clause)
text = f'p cnf {maximum} {len(clauses)}\n' + ''.join(' '.join(map(str, [*clause, 0])) + '\n' for clause in clauses)
Path(sys.argv[2]).write_text(text)
