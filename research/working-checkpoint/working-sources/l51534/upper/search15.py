"""Bounded exact search over biclique covers with shared OR subexpressions."""

from functools import lru_cache
from pathlib import Path
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from construct_graph_upper import bicliques, bits, subsets


def weight(mask):
    return bin(mask).count("1")


def composite(mask):
    return mask & (mask - 1) != 0


@lru_cache(None)
def decompositions(value):
    parts = list(subsets(value))[1:]
    return [(a, b) for a in parts for b in parts if a < b and a | b == value]


@lru_cache(None)
def synthesize(targets, remaining):
    if not targets:
        return ()
    if len(targets) > remaining or max(map(weight, targets)) > remaining + 1:
        return None
    largest = max(targets, key=lambda x: (weight(x), x))
    rest = targets - {largest}
    candidates = []
    for a, b in decompositions(largest):
        required = rest | {v for v in (a, b) if composite(v)}
        candidates.append((required, a, b))
    candidates.sort(key=lambda item: (len(item[0]), max(map(weight, item[0]), default=0)))
    for required, a, b in candidates:
        previous = synthesize(required, remaining - 1)
        if previous is not None:
            return previous + ((largest, a, b),)
    return None


def search(edges, budget):
    choices = list(bicliques(edges))
    all_edges = (1 << len(edges)) - 1
    at_edge = [[choice for choice in choices if choice[2] & 1 << i] for i in range(len(edges))]
    target_parts = {(a,b): frozenset(v for v in (a,b) if composite(v)) for a,b,_,_ in choices}

    @lru_cache(None)
    def min_terms(missing):
        if missing == 0:
            return 0
        e = min(bits(missing), key=lambda i: len(at_edge[i]))
        return 1 + min(min_terms(missing & ~covered) for _, _, covered, _ in at_edge[e])

    for terms in range(min_terms(all_edges), (budget + 1) // 2 + 1):
        or_cap = budget + 1 - 2 * terms

        @lru_cache(None)
        def visit(missing, targets, left):
            if len(targets) >= 3 and synthesize(targets, or_cap) is None:
                return None
            if missing == 0:
                or_gates = synthesize(targets, or_cap)
                return (or_gates, ()) if or_gates is not None else None
            if min_terms(missing) > left:
                return None
            e = min(bits(missing), key=lambda bit: len(at_edge[bit]))
            moves = []
            for a, b, covered, _ in at_edge[e]:
                extra = targets | target_parts[a,b]
                if len(extra) <= or_cap and max(map(weight, extra), default=0) <= or_cap + 1:
                    if min_terms(missing & ~covered) < left:
                        moves.append((a, b, covered, extra))
            for a,b,covered,extra in sorted(
                moves, key=lambda m: (-weight(m[2] & missing), len(m[3]))
            ):
                found = visit(missing & ~covered, extra, left - 1)
                if found is not None:
                    return found[0], found[1] + ((a,b),)
            return None

        result = visit(all_edges, frozenset(), terms)
        print(f"{terms} bicliques, {or_cap} input ORs: {visit.cache_info()}", flush=True)
        if result is not None:
            return result
    return None


def compile_gates(result):
    or_gates, products = result
    wires = {1 << i:i for i in range(8)}
    gates = []
    for v,a,b in or_gates:
        wires[v] = 8 + len(gates)
        gates.append(("or", wires[a], wires[b]))
    product_wires = []
    for a,b in products:
        product_wires.append(8 + len(gates))
        gates.append(("and", wires[a], wires[b]))
    output = product_wires[0]
    for w in product_wires[1:]:
        gates.append(("or", output, w))
        output = 7 + len(gates)
    return gates, output


def main():
    folder = Path(__file__).resolve().parent
    witness = json.loads((folder / "witness16.json").read_bytes())
    result = search(witness["edgePairs"], 15)
    if result is None:
        print("No 15-gate shared-OR biclique cover")
        return
    gates, output = compile_gates(result)
    assert len(gates) <= 15
    for mask in range(256):
        wires = [bool(mask & 1 << i) for i in range(8)]
        exact = any(wires[a] and wires[b] for a,b in witness["edgePairs"])
        for op,a,b in gates:
            wires.append((wires[a] and wires[b]) if op == "and" else (wires[a] or wires[b]))
        assert wires[output] == exact
    witness.update(gates=gates, output=output)
    (folder / "witness15.json").write_text(json.dumps(witness, indent=2) + "\n")
    print(f"Verified {len(gates)} gates on all 256 inputs", gates, output)


if __name__ == "__main__":
    main()
