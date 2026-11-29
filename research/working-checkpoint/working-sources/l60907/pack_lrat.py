#!/usr/bin/env python3
"""Emit a Lean unsatisfiability proof from the RUP support of an ASCII LRAT trace.

The Lean fragment expects F : List (List Nat) and open PEqualNP.Library.LRAT.
"""

import argparse
from collections import defaultdict
from functools import lru_cache
from heapq import heappop, heappush
from pathlib import Path


def literal(value):
    return 2 * abs(value) + (value < 0)


def read_dimacs(path):
    header = None
    clauses, pending = [], []
    with path.open(encoding="ascii") as source:
        for number, line in enumerate(source, 1):
            fields = line.split()
            if not fields or fields[0] == "c":
                continue
            if fields[0] == "p":
                if header is not None or len(fields) != 4 or fields[1] != "cnf":
                    raise ValueError(f"invalid DIMACS header at line {number}")
                header = tuple(map(int, fields[2:]))
                if min(header) < 0:
                    raise ValueError("negative DIMACS counts")
                continue
            if header is None:
                raise ValueError(f"DIMACS clause before header at line {number}")
            for field in fields:
                value = int(field)
                if abs(value) > header[0]:
                    raise ValueError(f"DIMACS variable out of range at line {number}")
                if value:
                    pending.append(literal(value))
                else:
                    clauses.append(tuple(pending))
                    pending = []
    if header is None or pending or len(clauses) != header[1]:
        raise ValueError("incorrect DIMACS header, clause count, or final terminator")
    return clauses


def index_lrat(source, formula_count):
    offsets = {}
    previous = formula_count
    while True:
        offset = source.tell()
        line = source.readline()
        if not line:
            raise ValueError("no empty-clause addition in the ASCII LRAT file")
        fields = line.split(maxsplit=2)
        if not fields or fields[0] == b"c":
            continue
        if len(fields) != 3:
            raise ValueError(f"incomplete LRAT line at byte {offset}")
        step = int(fields[0])
        if fields[1] == b"d":
            continue
        if step <= previous:
            raise ValueError(f"LRAT additions must increase: got {step} after {previous}")
        previous = step
        offsets[step] = offset
        if fields[1] == b"0":
            return offsets, step


def minimize_rup(assumed, unit_hints, conflict, antecedent):
    needed = set(antecedent) - assumed
    support = [(conflict, None)]
    for hint, unit, premise in reversed(unit_hints):
        inferred = unit ^ 1
        if inferred in needed:
            support.append((hint, unit))
            needed.remove(inferred)
            needed.update(value for value in premise if value != unit and value not in assumed)
    if needed:
        raise ValueError("RUP hint trimming left an unsupported literal")
    return tuple(reversed(support))


def verify_rup(step, clause, hints, get_clause):
    assumed = set(clause)
    known_false = assumed.copy()
    unit_hints = []
    for hint in hints:
        if not 0 < hint < step:
            raise ValueError(f"step {step}: unsupported RAT or non-earlier hint {hint}")
        antecedent = get_clause(hint)
        remaining = set(antecedent) - known_false
        if not remaining:
            return minimize_rup(assumed, unit_hints, hint, antecedent)
        if len(remaining) != 1:
            raise ValueError(f"step {step}: hint {hint} leaves {len(remaining)} literals")
        unit = remaining.pop()
        unit_hints.append((hint, unit, antecedent))
        known_false.add(unit ^ 1)
    raise ValueError(f"step {step}: no conflict at the end of its positive RUP hints")


def proof_support(path, formula):
    size = len(formula)
    with path.open("rb") as source:
        offsets, root = index_lrat(source, size)

        @lru_cache(maxsize=8192)
        def get_step(step):
            if step not in offsets:
                raise ValueError(f"unknown learned clause {step}")
            source.seek(offsets[step])
            fields = list(map(int, source.readline().split()))
            end = fields.index(0, 1)
            if fields[-1] != 0 or end == len(fields) - 1 or 0 in fields[end + 1:-1]:
                raise ValueError(f"invalid LRAT separators at step {step}")
            clause = tuple(dict.fromkeys(literal(value) for value in fields[1:end]))
            return clause, fields[end + 1:-1]

        def get_clause(step):
            return formula[step - 1] if step <= size else get_step(step)[0]

        supported, todo = {}, [root]
        while todo:
            step = todo.pop()
            if step in supported:
                continue
            clause, hints = get_step(step)
            support = verify_rup(step, clause, hints, get_clause)
            supported[step] = clause, support
            todo.extend(hint for hint, _ in support if hint > size)
    return sorted(supported.items()), len(offsets)


def encode_proof(formula, steps, segment_hints):
    last_used = {hint: i for i, (_, (_, support)) in enumerate(steps) for hint, _ in support}
    original = sorted(hint for hint in last_used if hint <= len(formula))
    keys = {hint: key for key, hint in enumerate(original)}
    fk = [0] * max(original, default=0)
    for hint, key in keys.items():
        fk[hint - 1] = key + 1

    ending = defaultdict(list)
    for hint, index in last_used.items():
        ending[index].append(hint)
    next_key, free = len(keys), []
    segments, boundaries = [], []
    tokens, hint_count = [], 0
    live = {hint: formula[hint - 1] for hint in original}
    for index, (step, (clause, support)) in enumerate(steps):
        # Hints see the old database. Once the step finishes, dead keys can be reused.
        hints = []
        for hint, unit in support:
            hints.append(keys[hint])
            if unit is not None:
                hints.append(unit)
        for hint in ending[index]:
            live.pop(hint)
            heappush(free, keys.pop(hint))
        if free:
            key = heappop(free)
        else:
            key = next_key
            next_key += 1
        if step in last_used:
            keys[step] = key
            live[step] = clause
        tokens.extend([key, *clause, 0, *hints])
        hint_count += len(support)
        if segment_hints and hint_count >= segment_hints and index + 1 < len(steps):
            segments.append(tokens)
            entries = sorted((keys[hint] + 1, c) for hint, c in live.items())
            boundaries.append([value for key, c in entries for value in (key, *c, 0)])
            tokens, hint_count = [], 0
    segments.append(tokens)
    return fk, segments, boundaries, next_key


def packed_words(tokens):
    width = max(1, max(tokens, default=0).bit_length())
    # Each word stays near 1024 bits; the checker can read up to 1024 fields.
    per_word = max(1, 1024 // width)
    words = []
    for start in range(0, len(tokens), per_word):
        word = 1
        for token in reversed(tokens[start:start + per_word]):
            word = (word << width) | token
        words.append(hex(word))
    return width, words


def render(fk, segments, boundaries):
    parts = ["set_option maxRecDepth 1000000", "set_option maxHeartbeats 0", ""]

    def data(name, tokens):
        width, words = packed_words(tokens)

        def define(label, ls):
            return f"private def {label} : List Nat := [" + ",\n".join(ls) + "]\n"

        chunk = 256
        if len(words) <= chunk:
            parts.append(define(name, words))
        else:
            names = []
            for start in range(0, len(words), chunk):
                label = f"{name}_{len(names)}"
                parts.append(define(label, words[start:start + chunk]))
                names.append(label)
            parts.append(f"private def {name} : List Nat := " + " ++ ".join(names) + "\n")
        return width

    width = data("certificateKeysPacked", fk)
    parts.append(f"private noncomputable def certificateKeys : List Nat := unpack {width} certificateKeysPacked\n")
    for index, boundary in enumerate(boundaries, 1):
        width = data(f"certificateLivePacked{index}", boundary)
        parts.append(f"private noncomputable def certificateLive{index} : List (List Nat) :=\n"
                     f"  decodeF (unpack {width} certificateLivePacked{index})\n")
    for index, tokens in enumerate(segments):
        label = f"certificateProof{index}"
        width = data(label, tokens)
        if len(segments) == 1:
            parts.append(f"private theorem certificateUnsat : ¬ FormulaSat F :=\n"
                         f"  checkW_sound F certificateKeys {width} {label} (by decide +kernel)\n")
        elif index == 0:
            parts.append("private theorem certificateSegment0 :\n"
                         "    ∀ a, (∀ c ∈ F, ClauseSat a c) → EntriesSat a certificateLive1 :=\n"
                         f"  checkFirst_sound F certificateKeys {width} {label} certificateLive1 (by decide +kernel)\n")
        elif index + 1 < len(segments):
            parts.append(f"private theorem certificateSegment{index} :\n"
                         f"    ∀ a, EntriesSat a certificateLive{index} → EntriesSat a certificateLive{index + 1} :=\n"
                         f"  checkSeg_sound certificateLive{index} {width} {label} certificateLive{index + 1} (by decide +kernel)\n")
        else:
            parts.append(f"private theorem certificateSegment{index} :\n"
                         f"    ∀ a, EntriesSat a certificateLive{index} → False :=\n"
                         f"  checkLast_sound certificateLive{index} {width} {label} (by decide +kernel)\n")
    if len(segments) > 1:
        application = "certificateSegment0 a ha"
        for index in range(1, len(segments)):
            application = f"certificateSegment{index} a ({application})"
        parts.append(f"private theorem certificateUnsat : ¬ FormulaSat F := fun ⟨a, ha⟩ =>\n  {application}\n")
    return "\n".join(parts)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cnf", type=Path)
    parser.add_argument("lrat", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--segment-hints", type=int, default=0)
    parser.add_argument("--max-bytes", type=int, default=500 * 1024)
    args = parser.parse_args()
    if args.segment_hints < 0 or args.max_bytes <= 0:
        parser.error("expected nonnegative segment size and positive byte cap")
    try:
        formula = read_dimacs(args.cnf)
        steps, input_steps = proof_support(args.lrat, formula)
        fk, segments, boundaries, keys = encode_proof(formula, steps, args.segment_hints)
        fragment = render(fk, segments, boundaries).encode("utf-8")
        print(f"clauses={len(formula)} loaded={sum(key != 0 for key in fk)} keys={keys} "
              f"additions={len(steps)}/{input_steps} hints={sum(len(support) for _, (_, support) in steps)} "
              f"tokens={sum(map(len, segments))} segments={len(segments)} bytes={len(fragment)}",
              flush=True)
        if len(fragment) > args.max_bytes:
            raise ValueError(f"fragment exceeds the {args.max_bytes}-byte cap")
        args.output.write_bytes(fragment)
    except (ValueError, OSError) as exc:
        parser.exit(2, f"{exc}\n")


if __name__ == "__main__":
    main()
