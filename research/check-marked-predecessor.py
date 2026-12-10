"""Replay the marked-predecessor readout against a direct finite scan."""
from bisect import bisect_left
from random import Random


def run(bits, diagram, states=0):
    for i, bit in enumerate(bits):
        states = diagram[i][states][bit]
    return states


def prefix_counts(diagram, accepted, depth):
    layers = [[int(state in accepted) for state in range(len(diagram[0]))]]
    for row in reversed(diagram):
        child = layers[-1]
        layers.append([child[zero] + child[one] for zero, one in row])
    assert len(layers) == depth + 1
    return list(reversed(layers))


def predecessor_readout(query, rank, marker, readout, accepted, positive, counts):
    total = 0
    depth = len(query)
    chosen = 0
    for split, digit in enumerate(query):
        if not digit:
            continue
        marked = run(query[:split] + (0,), marker)
        payload = run(query[:split] + (0,), readout)
        near = 0
        prefix = marker[split][run(query[:split], marker)][1]
        for pos in range(split + 1, depth):
            zero, one = marker[pos][prefix]
            if query[pos]:
                near = min(rank, near + counts[pos + 1][zero])
                prefix = one
            else:
                prefix = zero
        need = rank - near
        if not 0 < need <= counts[split + 1][marked]:
            continue
        chosen += 1
        for pos in range(split + 1, depth):
            zero, one = marker[pos][marked]
            high_count = counts[pos + 1][one]
            direction = int(need <= high_count)
            if not direction:
                need -= high_count
            marked = marker[pos][marked][direction]
            payload = readout[pos][payload][direction]
        assert marked in accepted
        total ^= int(payload in positive)
    assert chosen <= 1
    return total


random = Random(12457)
checks = 0
for depth in range(1, 8):
    for _ in range(5):
        width = 5
        marker, readout = [
            [[tuple(random.randrange(width) for _ in (0, 1)) for _ in range(width)]
             for _ in range(depth)]
            for _ in (0, 1)
        ]
        accepted, positive = [{state for state in range(width) if random.randrange(2)}
                              for _ in (0, 1)]
        addresses = [tuple(int(bit) for bit in f'{value:0{depth}b}')
                     for value in range(1 << depth)]
        marked = [i for i, bits in enumerate(addresses) if run(bits, marker) in accepted]
        counts = prefix_counts(marker, accepted, depth)
        for value, bits in enumerate(addresses):
            before = bisect_left(marked, value)
            for rank in range(1, 10):
                expected = (before >= rank
                            and run(addresses[marked[before - rank]], readout) in positive)
                assert predecessor_readout(bits, rank, marker, readout,
                                           accepted, positive, counts) == expected
                checks += 1
print(f'Checked {checks} address/rank pairs in 35 finite diagram pairs.')
