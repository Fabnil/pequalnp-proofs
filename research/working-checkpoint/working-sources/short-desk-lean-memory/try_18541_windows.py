"""Walk equal-size circuits and replace shallow windows of the five-output circuit."""

from collections import Counter
from itertools import combinations
import json
from pathlib import Path
import random
import time

from try_18541 import FULL, INPUTS, NEG, POS, evaluate, is_witness, seed


def rebuild(gates, outputs, wire, expression):
    assigned = {w: w for w in range(INPUTS)}
    shared = {}
    result = []

    def visit(node):
        if isinstance(node, int):
            if node not in assigned:
                assigned[node] = visit(expression if node == wire else gates[node - INPUTS])
            return assigned[node]
        op, a, b = node
        a, b = sorted((visit(a), visit(b)))
        if a == b:
            return a
        key = (op, a, b)
        if key not in shared:
            shared[key] = INPUTS + len(result)
            result.append(key)
        return shared[key]

    return result, [visit(w) for w in outputs]


def shape(gates, outputs):
    codes = list(range(INPUTS))
    for op, a, b in gates:
        codes.append(hash((op, *sorted((codes[a], codes[b])))))
    return tuple(codes[o] for o in outputs)


def dependencies(gates):
    deps = [0] * INPUTS
    for _, a, b in gates:
        deps.append((1 << a) | (1 << b) | deps[a] | deps[b])
    return deps


def care(gates, outputs, replaced):
    low = evaluate(gates, replaced, 0)
    high = evaluate(gates, replaced, FULL)
    need_one = need_zero = 0
    for w, positive, negative in zip(outputs, POS, NEG):
        need_one |= positive & ~low[w]
        need_zero |= negative & high[w]
    return need_one, need_zero


def pairs(sources, need_one, need_zero):
    and_terms = [(w, value & need_zero) for w, value in sources if value & need_one == need_one]
    for (a, bad_a), (b, bad_b) in combinations(and_terms, 2):
        if not bad_a & bad_b:
            yield 0, a, b
    or_terms = [(w, need_one & ~value) for w, value in sources if not value & need_zero]
    for (a, miss_a), (b, miss_b) in combinations(or_terms, 2):
        if not miss_a & miss_b:
            yield 1, a, b


def probe(gates, outputs, visited, rng, expired, counts):
    size = len(gates)
    values = evaluate(gates)
    deps = dependencies(gates)
    wires = list(range(INPUTS, INPUTS + size))
    rng.shuffle(wires)
    equal = None
    equal_rank = -1.0
    equal_shapes = set()
    windows = []

    def consider(wire, replacement, cost):
        nonlocal equal, equal_rank
        counts[f"trials_{cost}"] += 1
        result = rebuild(gates, outputs, wire, replacement)
        new_gates, new_outputs = result
        if len(new_gates) < size:
            assert is_witness(*result)
            return result
        if len(new_gates) == size:
            key = shape(*result)
            if key in visited or key in equal_shapes:
                return None
            equal_shapes.add(key)
            deps = dependencies(new_gates)
            main_cone = deps[new_outputs[0]]
            sharing = sum(1 for o in new_outputs[1:] if main_cone & (1 << o))
            rank = 2 * sharing + rng.random()
            if rank > equal_rank:
                equal, equal_rank = result, rank
        return None

    for wire in wires:
        if expired():
            break
        need_one, need_zero = care(gates, outputs, wire)
        sources = [(i, v) for i, v in enumerate(values) if i != wire and not deps[i] & (1 << wire)]
        rng.shuffle(sources)
        without, _ = rebuild(gates, outputs, wire, 0)
        removed = size - len(without)
        for a, v in sources:
            if v & need_one == need_one and not v & need_zero:
                result = consider(wire, a, 0)
                if result is not None:
                    return result
        for replacement in pairs(sources, need_one, need_zero):
            result = consider(wire, replacement, 1)
            if result is not None:
                return result
        if removed >= 2:
            windows.append((wire, sources, need_one, need_zero))

    for wire, sources, need_one, need_zero in windows:
        if expired():
            break
        counts["two_gate_windows"] += 1
        for c, v in sources:
            if expired():
                break
            for op in (0, 1):
                if op == 0 and (v & need_one == need_one):
                    one, zero = need_one, need_zero & v
                elif op == 1 and not v & need_zero:
                    one, zero = need_one & ~v, need_zero
                else:
                    continue
                for inside in pairs(sources, one, zero):
                    result = consider(wire, (op, inside, c), 2)
                    if result is not None:
                        return result
    if equal is not None:
        assert is_witness(*equal)
    return equal


def main():
    scratch = Path(__file__).resolve().parent
    baseline = json.loads((scratch / "18541-best.json").read_text())
    best = baseline["gates"], baseline["outputs"]
    assert is_witness(*best)
    started = time.process_time()
    wall_end = time.monotonic() + 58.0
    rng = random.Random(18542)
    counts = Counter()
    visited = {shape(*best)}

    def expired():
        return time.process_time() - started >= 54.0 or time.monotonic() >= wall_end

    current = best
    while len(best[0]) > 50 and not expired():
        counts["walks"] += 1
        for _ in range(8):
            if expired():
                break
            counts["states"] += 1
            next_state = probe(*current, visited, rng, expired, counts)
            if next_state is None:
                break
            visited.add(shape(*next_state))
            if len(next_state[0]) == len(current[0]):
                counts["neutral_steps"] += 1
            else:
                counts["decreasing_steps"] += 1
            current = next_state
            if len(current[0]) < len(best[0]):
                best = current
                print(f"Improved to {len(best[0])} gates", flush=True)
                if len(best[0]) <= 50:
                    break
        current = seed(rng, rng.choice((0.0, 0.0, 0.07, 0.18, 0.4, 1.0)))
        visited.add(shape(*current))

    assert is_witness(*best)
    elapsed = time.process_time() - started
    report = dict(gates=best[0], outputs=best[1], counts=dict(counts), cpu_seconds=elapsed)
    (scratch / "18541-window-best.json").write_text(json.dumps(report) + "\n")
    print(f"Best exact monotone test witness: {len(best[0])} gates after {elapsed:.2f}s CPU.")
    print(dict(counts))


if __name__ == "__main__":
    main()
