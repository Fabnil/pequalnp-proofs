"""Remove gates using exact observability on the one-hot promise."""

from __future__ import annotations

import json

from candidate_cover import BASE, DIM, FULL, ROOT, evaluate, parse_codes, parse_rows, truth_tables


def rebuild(code, output, wire, replacement):
    compact = []
    assigned = {i: i for i in range(BASE)}

    def visit(index):
        if index in assigned:
            return assigned[index]
        if index == wire and isinstance(replacement, int):
            return visit(replacement)
        op, a, b = replacement if index == wire else code[index - BASE]
        a, b = visit(a), visit(b)
        assigned[index] = BASE + len(compact)
        compact.append((op, a, b))
        return assigned[index]

    return compact, visit(output)


def replacement_gates(sources, positive, negative):
    for index, value in sources:
        if not (value & positive) and (value & negative) == negative:
            yield 2, index, index

    and_terms = [(index, value & negative) for index, value in sources
                 if (value & positive) == positive]
    for i, (a, forbidden_a) in enumerate(and_terms):
        for b, forbidden_b in and_terms[i + 1:]:
            if not (forbidden_a & forbidden_b):
                yield 0, a, b

    or_terms = [(index, positive & ~value) for index, value in sources
                if not (value & negative)]
    for i, (a, missing_a) in enumerate(or_terms):
        for b, missing_b in or_terms[i + 1:]:
            if not (missing_a & missing_b):
                yield 1, a, b


def improve(code, output):
    values = truth_tables(code)
    dependencies = [0] * BASE
    for _, a, b in code:
        dependencies.append((1 << a) | (1 << b) | dependencies[a] | dependencies[b])
    best_code, best_output = code, output
    for wire in range(BASE + len(code) - 1, BASE - 1, -1):
        care = truth_tables(code, flip=wire)[output] ^ values[output]
        current = values[wire]
        sources = [(i, value) for i, value in enumerate(values)
                   if i != wire and not (dependencies[i] & (1 << wire))]
        for source, value in sources:
            if not ((value ^ current) & care):
                new_code, new_output = rebuild(code, output, wire, source)
                if len(new_code) < len(best_code):
                    best_code, best_output = new_code, new_output

        pruned, _ = rebuild(code, output, wire, 0)
        if len(pruned) + 1 >= len(best_code):
            continue
        positive = current & care
        negative = (FULL ^ current) & care
        for replacement in replacement_gates(sources, positive, negative):
            new_code, new_output = rebuild(code, output, wire, replacement)
            if len(new_code) < len(best_code):
                best_code, best_output = new_code, new_output
    return best_code, best_output


def main():
    rows = parse_rows(ROOT / ".pnp-local/public/L-meta-20580.row.json")
    target = sum(mask << (DIM * row) for row, mask in enumerate(rows))
    code = parse_codes(ROOT / "pequalnp-proofs/lean/PEqualNP/Outside/L_meta_20578.lean")
    output = BASE + len(code) - 1
    witness = ROOT / ".pnp-local/runs/L-meta-20580.candidate.json"
    if witness.exists():
        prior = json.loads(witness.read_text(encoding="utf-8"))
        if len(prior["codes"]) < len(code):
            code, output = prior["codes"], prior["output"]
    if evaluate(code, output) != target:
        raise ValueError("Starting circuit fails on the promise")

    while True:
        new_code, new_output = improve(code, output)
        if len(new_code) >= len(code):
            break
        if evaluate(new_code, new_output) != target:
            raise ValueError("Rewritten circuit fails on the promise")
        code, output = new_code, new_output
        witness.write_text(json.dumps({"codes": code, "output": output}) + "\n", encoding="utf-8")
        print(f"Verified rewritten witness: {len(code)} gates", flush=True)
    print(f"Best verified witness: {len(code)} gates", flush=True)


if __name__ == "__main__":
    main()
