"""Find 4-by-6 Desk bounds with a two-column restriction to a checked 4-by-4 bound."""
from argparse import ArgumentParser
from itertools import combinations, permutations
import json
from pathlib import Path
import re


TITLE = re.compile(
    r"It is false that: One-a-side promise: the 4 by 6 bipartite graph "
    r"with mask (\d+) has a fan-in-two AND/OR circuit of at most 11 gates"
)


def donor_patterns():
    orders = list(permutations(range(4)))
    patterns = {}
    for donor, unit in [(4732, "L-meta-6340"), (4733, "L-meta-6341")]:
        edges = [(i, j) for i in range(4) for j in range(4) if donor >> (4 * i + j) & 1]
        for rows in orders:
            for cols in orders:
                direct = sum(1 << (4 * rows[i] + cols[j]) for i, j in edges)
                transpose = sum(1 << (4 * cols[j] + rows[i]) for i, j in edges)
                for mask, swap in [(direct, False), (transpose, True)]:
                    patterns.setdefault(mask, (donor, unit, rows, cols, swap))
    return patterns


def match(mask, patterns):
    edges = [[bool(mask >> (6 * row + col) & 1) for col in range(6)] for row in range(4)]
    for kept in combinations(range(6), 4):
        minor = sum(
            1 << (4 * row + slot)
            for row in range(4) for slot, col in enumerate(kept)
            if edges[row][col]
        )
        if minor not in patterns:
            continue
        removed = sorted(set(range(6)) - set(kept))
        witness = []
        for col in removed:
            triples = [
                (row, off, on)
                for row in range(4) if edges[row][col]
                for off in kept if not edges[row][off]
                for on in kept if edges[row][on]
            ]
            if not triples:
                break
            row, off, on = triples[0]
            witness.append({"drop": col, "row": row, "negative": off, "positive": on})
        if len(witness) != len(removed):
            continue
        donor, unit, rows, cols, swap = patterns[minor]
        return {
            "mask": mask, "donor": unit, "donor_mask": donor,
            "transpose": swap, "kept": kept,
            "donor_rows": [kept[i] for i in rows] if swap else rows,
            "donor_cols": cols if swap else [kept[i] for i in cols],
            "deletions": witness,
        }
    return None


def main():
    parser = ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--board", type=Path)
    group.add_argument("--mask", type=int)
    args = parser.parse_args()
    patterns = donor_patterns()
    if args.mask is not None:
        print(json.dumps(match(args.mask, patterns)))
        return
    board = json.loads(args.board.read_bytes())
    for gap in board["gaps"]:
        if not gap.get("offerable") or gap.get("held") or gap.get("kind") != "refute":
            continue
        title = TITLE.fullmatch(gap.get("title", ""))
        if title and re.fullmatch(r"L-meta-[0-9]+", gap["id"]):
            found = match(int(title[1]), patterns)
            if found:
                print(json.dumps({"unit": gap["id"], **found}))


if __name__ == "__main__":
    main()
