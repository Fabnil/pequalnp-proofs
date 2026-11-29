"""Count empty projection recipes for the already enumerated 48488 closures."""

from collections import Counter
from functools import lru_cache
import json
from pathlib import Path
import runpy
from statistics import median
import time


TMP = Path('.pnp-local/tmp')
HINTS = TMP / 'desk-48488-all-hints.3ia6Pq'
DATA = TMP / 'line-resolution-agent'
DAG = Path('.pnp-local/runs/L-meta-48488.restricted-quotient13-sorted.json')
numeric = runpy.run_path(str(TMP / 'desk-48488-masked-sym.j0bc7N/verify.py'))
advance, canonical, candidates, stock = (numeric[k] for k in ('advance','canonical','candidates','stock'))
candidates = lru_cache(16384)(candidates)


def select(program, token):
    at = 0
    while program[at] >= 64:
        bit = program[at] - 64
        at += 2 + (program[at+1] if token >> bit & 1 else 0)
    return program[at]


def histogram(values):
    if not values:
        return {'histogram': {}}
    ordered = sorted(values)
    return {'median':median(ordered), 'p90':ordered[(len(ordered)-1)*9//10],
            'max':ordered[-1], 'histogram':dict(sorted(Counter(ordered).items()))}


def profile(words, fuel, history, initial, cut, lower):
    projected = [canonical(w,cut) for w in words]
    needed = set(projected) - initial
    start = len(needed)
    remaining = max(fuel - projected.count(0), 0)
    if not needed:
        assert remaining < lower
        return (0,0,0,0)

    trace = [tuple(canonical(w,cut) for w in record) for record in history]
    for z,a,b in reversed(trace):
        if z in needed:
            if a not in initial:
                needed.add(a)
            if b not in initial:
                needed.add(b)
    assert remaining + len(needed) < lower
    depth = dict.fromkeys(initial,0)
    replay = 0
    for z,a,b in trace:
        if z in needed and z not in depth and a in depth and b in depth and z in candidates(a,b,cut):
            depth[z] = 1 + max(depth[a],depth[b])
            replay += 1
    assert all(v in depth for v in projected) and remaining + replay < lower
    return (start,len(needed),replay,max(depth[v] for v in projected))


def main():
    begin = time.monotonic()
    dag = json.loads(DAG.read_text())
    choices = json.loads((HINTS/'eligible.json').read_text())
    programs = json.loads((HINTS/'programs-wide.json').read_text())
    cuts = choices['bounds']
    assert [[b['mask'], b['cost']] for b in dag['bounds']] == cuts
    assert len(dag['nodes']) == len(choices['eligible']) == len(programs)
    banks = [set(stock(cut)) | {0} for cut,_ in cuts]
    mask = dag['mask']
    initial = stock(mask)
    states = []
    for entry in dag['nodes']:
        p, token = entry['parent'], entry['token']
        state = advance(*states[p-1], token, mask) if p else (
            tuple(w for i,w in enumerate(initial) if token >> i & 1),dag['fuel'],())
        states.append(state)

    @lru_cache(None)
    def free_labels(w):
        return sum(1 << i for i, ((cut,_),bank) in enumerate(zip(cuts,banks)) if canonical(w,cut) in bank)

    total = selected_empty = any_empty = alternates_empty = eligible_count = 0
    measures = [[], [], [], []]
    full = (1 << len(cuts)) - 1
    for state, programme, entries in zip(states, programs, choices['eligible']):
        for token, eligibility in entries:
            total += 1
            eligible_count += eligibility.bit_count()
            selected = select(programme,token)
            assert eligibility >> selected & 1
            words,fuel,history = advance(*state,token,mask)
            empty_choices = eligibility & full
            for w in words:
                empty_choices &= free_labels(w)
                if empty_choices == 0:
                    break
            empty = bool(empty_choices >> selected & 1)
            selected_empty += empty
            any_empty += bool(empty_choices)
            alternates_empty += empty_choices.bit_count() - empty
            cut,lower = cuts[selected]
            values = profile(words,fuel,history,banks[selected],cut,lower)
            assert (values[0] == 0) == empty
            if not empty:
                for column,value in zip(measures,values):
                    column.append(value)

    assert total == 185483
    result = dict(closures=total, eligible_pairs=eligible_count, selected_empty=selected_empty,
                  closures_with_any_empty=any_empty, alternate_eligible_empty_occurrences=alternates_empty,
                  nonempty_selected_with_empty_alternative=any_empty-selected_empty,
                  histogram_nonempty={key:histogram(values) for key,values in zip(
                      ('live_new_words','dependency_closed_words','replayed_wires','dependency_depth'),measures)},
                  elapsed_seconds=round(time.monotonic()-begin,3))
    print(json.dumps(result,indent=2))
    (DATA/'projection48488-profile.json').write_text(json.dumps(result,indent=2)+'\n')


if __name__=='__main__':
    main()
