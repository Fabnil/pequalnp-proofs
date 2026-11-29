"""Recombine relabeled Res(2) proofs by tracking the union of their dependencies."""

from collections import defaultdict
from itertools import permutations
import json
from pathlib import Path
import subprocess
import sys
import time

from php43_backward_pool import backward, bits, seed_lines, solve, steps


def pruned_orbit(seed, wide):
    lines = list(seed)
    index = {line: i for i, line in enumerate(lines)}
    old_terms = sorted({t for line in seed for t in line})
    base = {i: [r for r in backward(seed[i], index, old_terms) if max(r[1]) < i]
            for i in range(22, 51)}
    assert all(base.values())
    rules = defaultdict(set)
    for p in permutations(range(4)):
        for h in permutations(range(3)):
            change = [1 << (2 * (3 * p[i // 6] + h[(i // 2) % 3]) + (i % 2)) for i in range(24)]
            new_term = {t: sum(change[b.bit_length() - 1] for b in bits(t)) for t in old_terms}
            item = []
            for line in seed:
                mapped = frozenset(new_term[t] for t in line)
                if mapped not in index:
                    index[mapped] = len(lines)
                    lines.append(mapped)
                item.append(index[mapped])
            for i, choices in base.items():
                for op, deps, used in choices:
                    rules[item[i]].add((op, tuple(item[j] for j in deps), tuple(new_term[t] for t in used)))
    if wide:
        pivots = sorted({t for line in lines for t in line})
        for i in range(22, len(lines)):
            rules[i].update(r for r in backward(lines[i], index, pivots) if i not in r[1])
    return lines, rules


def add_intermediates(lines, rules, auxiliary_from=None):
    original = len(lines)
    source = steps(lines, max_width=4)
    if auxiliary_from is not None:
        source = {line: options for line, options in source.items()
                  if any(any(p >= auxiliary_from for p in entry[1]) for entry in options)}
    known = set(lines)
    lines += sorted((x for x in source if x not in known), key=lambda x: (len(x), sorted(x)))
    bank = {line: i for i, line in enumerate(lines)}
    pivots = sorted({t for line in lines for t in line})
    touched = set()
    for i in range(22, original):
        for rule in backward(lines[i], bank, pivots):
            if i not in rule[1] and any(j >= original for j in rule[1]):
                rules[i].add(rule)
                touched.update(j for j in rule[1] if j >= original)
    for j in touched:
        rules[j] = source[lines[j]]
    print('retained new intermediate lines', len(touched), flush=True)
    return lines, rules


def reconstruct(lines, rules, stock):
    unknown = set(b.bit_length() - 1 + 22 for b in bits(stock))
    chosen = {i: ('ax', (), ()) for i in range(22)}
    while unknown and 50 not in chosen:
        previous = len(unknown)
        for i in sorted(unknown):
            rule = next((r for r in sorted(rules[i]) if all(j in chosen for j in r[1])), None)
            if rule is not None:
                chosen[i] = rule
                unknown.remove(i)
        if len(unknown) == previous:
            return None
    if 50 not in chosen:
        return None
    output, assigned = [], {}

    def emit(i):
        if i not in assigned:
            rule, parents, terms = chosen[i]
            deps = [emit(j) for j in parents]
            assigned[i] = len(output)
            output.append({'line': sorted(lines[i]), 'rule': rule, 'parents': deps, 'terms': list(terms)})
        return assigned[i]

    emit(50)
    assert len(output) <= 51
    return output


def search(lines, rules, seconds, capacity):
    available = {i: [0] if i < 22 else [] for i in range(len(lines))}
    ordered = [(i, {tuple(sorted(set(r[1]))) for r in rules[i]}) for i in sorted(rules)]
    stop = time.monotonic() + seconds
    for iteration in range(40):
        changed = 0
        for i, choices in ordered:
            flag = 1 << (i - 22)
            best = available[i]
            options = set(best)
            for support in choices:
                if len(support) == 1:
                    parent = support[0]
                    options.update(a | flag for a in available[parent] if not a & flag)
                else:
                    a, b = support
                    for x in available[a]:
                        for y in available[b]:
                            merged = x | y
                            if not merged & flag:
                                options.add(merged | flag)
            ranked = sorted(options, key=lambda x: (bin(x).count('1'), x))
            newer = []
            for reached in ranked:
                cost = bin(reached).count('1')
                if cost > 28:
                    break
                if all(best_prior & reached != best_prior for best_prior in newer):
                    newer.append(reached)
                if len(newer) >= capacity:
                    break
            if newer != best:
                changed += 1
                available[i] = newer
            if i == 50 and newer:
                return reconstruct(lines, rules, newer[0])
            if time.monotonic() >= stop:
                print('frontier time limit', iteration, changed, flush=True)
                return None
        print('round', iteration, 'changed', changed, flush=True)
        if changed == 0:
            return None
    return None


def sparse_search(lines, rules, seconds, near=False):
    entries = []
    for out, family in rules.items():
        for parents in sorted({tuple(sorted(set(r[1]))) for r in family}):
            entries.append(f'{out} {parents[0]} {parents[-1]}')
    instance = f'{len(lines)} {len(entries)}\n' + '\n'.join(entries) + '\n'
    binary = Path(__file__).with_name('php43_sparse_support')
    alternatives = set()
    for cap, seed in [(5, 189), (11, 417)]:
        args = [str(binary.resolve()), str(cap), str(seconds), str(seed)]
        if near:
            args.append('near')
        result = subprocess.run(args,
            input=instance, text=True, capture_output=True, timeout=seconds + 5, check=True)
        print('sparse beam', cap, result.stderr.splitlines()[-1:] or ['cutoff'], flush=True)
        for line in result.stdout.splitlines():
            ids = [int(i) for i in line.split()]
            assert len(ids) == len(set(ids)) and len(ids) <= 29 and 50 in ids
            if len(ids) <= 28:
                proof = reconstruct(lines, rules, sum(1 << (i - 22) for i in ids))
                assert proof is not None and len(proof) <= 50
                return proof, alternatives
            alternatives.add(tuple(ids))
    return None, alternatives


def shrink_to_near(lines, rules, core_count, alternatives):
    chosen = sorted(set(range(core_count)).union(*(set(have) for have in alternatives)))
    old_to_new = {old: i for i, old in enumerate(chosen)}
    filtered = {}
    for i in chosen[22:]:
        filtered[old_to_new[i]] = {
            (op, tuple(old_to_new[j] for j in deps), terms)
            for op, deps, terms in rules[i] if all(j in old_to_new for j in deps)
        }
        assert filtered[old_to_new[i]], i
    return [lines[i] for i in chosen], filtered


if __name__ == '__main__':
    source, output = map(Path, sys.argv[1:3])
    seconds = int(sys.argv[3])
    lines, rules = pruned_orbit(seed_lines(source), '--backward' in sys.argv)
    core_count = len(lines)
    print('orbit lines', len(lines), 'rules', sum(map(len, rules.values())), flush=True)
    if '--extend' in sys.argv:
        lines, rules = add_intermediates(lines, rules)
    if '--sparse' in sys.argv:
        candidate, alternatives = sparse_search(lines, rules, seconds, '--near' in sys.argv)
        if candidate is None and alternatives:
            for trial in sorted(alternatives):
                stock = sum(1 << (i - 22) for i in trial)
                for remove in trial:
                    if remove != 50:
                        candidate = reconstruct(lines, rules, stock ^ (1 << (remove - 22)))
                        if candidate is not None:
                            assert len(candidate) <= 50
                            break
                if candidate is not None:
                    break
            if candidate is None:
                reduced, reduced_rules = shrink_to_near(lines, rules, core_count, alternatives)
                print('near proofs', len(alternatives), 'extra retained lines', len(reduced) - core_count, flush=True)
                if len(reduced) > core_count:
                    lines, rules = add_intermediates(reduced, reduced_rules, auxiliary_from=core_count)
                    candidate, _ = sparse_search(lines, rules, seconds)
    else:
        candidate = search(lines, rules, seconds, 14)
    if candidate is None and '--exact' in sys.argv:
        candidate = solve(lines, rules, seconds, output.with_suffix('.smt2'), boolean=True)
    if candidate is not None:
        output.write_text(json.dumps(candidate, indent=2) + '\n')
        print('proof lines', len(candidate), flush=True)
