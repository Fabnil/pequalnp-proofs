"""Check whether exact bounds on both vertex cofactors improve a deletion bound."""

import json
from pathlib import Path
import sys

from scan_graph_restrictions import accepted_lowers, canonical


def opposite(edges, p, lowers):
    neighbors = {b if a == p else a for a, b in edges if p in (a, b)}
    retained = [v for v in range(8) if v not in neighbors and v != p]
    index = {v: j for j, v in enumerate(retained)}
    small = tuple((index[a], index[b]) for a, b in edges if a in index and b in index)
    if not small:
        return len(neighbors)-1, None
    record = lowers[len(retained)].get(canonical(len(retained), small)[0])
    if record is None:
        return len(neighbors)+1, None
    return len(neighbors)+record['bound'], record


def main():
    records = json.loads(Path(sys.argv[1]).read_text())
    lowers = accepted_lowers((2, 3, 4, 5, 6))
    print({n: {'graphs':len(known), 'max_bound':max([x['bound'] for x in known.values()], default=0)}
           for n, known in lowers.items()}, flush=True)
    improvements = []
    for row in records:
        strongest = row['lower']
        reason = None
        for v, deletion in row['lowers'].items():
            positive, accepted = opposite(row['edges'], int(v), lowers)
            negative = deletion['bound']
            improved = max(positive+1, negative+1, min(positive,negative)+2)
            if improved > strongest:
                strongest = improved
                reason = dict(vertex=int(v), zero=negative, one=positive, true_certificate=accepted)
        if reason:
            improvements.append(dict(row, lower=strongest, paired_restriction=reason))
            print(row['id'], row['lower'], strongest, reason, flush=True)
    Path(sys.argv[2]).write_text(json.dumps(improvements, indent=2)+'\n')


if __name__ == '__main__':
    main()
