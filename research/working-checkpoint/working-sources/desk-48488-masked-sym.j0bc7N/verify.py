import itertools
import json
from pathlib import Path


STOCK = tuple(sum(1 << row for row in range(64) if row >> j & 1) for j in range(6))


def canonical(word, mask):
    masked = word & mask
    return min(masked, masked ^ mask)


def stock(mask):
    return sorted({canonical(w, mask) for w in STOCK} - {0})


def pull(word, permutation):
    return sum(((word >> source) & 1) << target for target, source in enumerate(permutation))


def candidates(left, right, mask):
    return tuple(canonical(w, mask) for w in (
        left & right, left | right, left & ~right, right & ~left,
    ))


def excludes(words, fuel, history, cut):
    mask, cost = cut['mask'], cut['cost']
    initial = set(stock(mask)) | {0}
    projected = [canonical(w, mask) for w in words]
    needed = set(projected) - initial
    remaining = max(fuel - projected.count(0), 0)
    if remaining + len(needed) >= cost:
        return False
    for z, a, b in reversed(history):
        if canonical(z, mask) in needed:
            needed.update({canonical(a, mask), canonical(b, mask)} - initial)
        if remaining + len(needed) >= cost:
            return False
    available = initial.copy()
    for z, a, b in history:
        z, a, b = (canonical(w, mask) for w in (z, a, b))
        if z in needed and a in available and b in available and z in candidates(a, b, mask):
            available.add(z)
    return set(projected) <= available and remaining + len(available - initial) < cost


def advance(words, fuel, history, token, mask):
    i, j, op, keep = token >> 8, token >> 4 & 15, token >> 2 & 3, token & 3
    assert 0 <= i < j < len(words) and fuel > 0
    left, right = words[i], words[j]
    new_value = candidates(left, right, mask)[op]
    assert new_value and new_value not in words
    next_words = [w for q, w in enumerate(words) if q not in (i, j)]
    next_words.append(new_value)
    next_words.extend(w for k, w in enumerate((left, right)) if keep >> k & 1)
    assert len(next_words) <= fuel
    return tuple(sorted(next_words)), fuel - 1, history + ((new_value, left, right),)


def verify(certificate):
    mask = certificate['mask']
    goal = canonical(certificate['table'], mask)
    free = stock(mask)
    syms = certificate['symmetries']
    assert syms[0] == list(range(64))
    assert certificate['status'] == 'exhausted'
    for p in syms:
        assert sorted(p) == list(range(64))
        assert all(mask >> i & 1 or source == i for i, source in enumerate(p))
        assert pull(mask, p) == mask
        assert canonical(pull(goal, p), mask) == goal
        assert sorted(canonical(pull(w, p), mask) for w in free) == free

    def separates(words):
        yes, no = set(), set()
        for row in range(64):
            if mask >> row & 1:
                key = sum(((w >> row) & 1) << j for j, w in enumerate(words))
                bucket = yes if goal >> row & 1 else no
                bucket.add(key)
        return yes.isdisjoint(no)

    def root(token):
        return tuple(w for j, w in enumerate(free) if token >> j & 1), certificate['fuel'], ()

    states = []
    for data in certificate['nodes']:
        token, parent = data['token'], data['parent']
        if parent:
            state = advance(*states[parent - 1], token, mask)
        else:
            state = root(token)
        assert goal not in state[0]
        states.append(state)

    def check_link(state, dest, sym):
        words, fuel, _ = state
        p = syms[sym]
        transformed = tuple(sorted(canonical(pull(w, p), mask) for w in words))
        assert (transformed, fuel) == states[dest][:2]

    root_links = {token: (dest, sym) for token, dest, sym in certificate['roots']}
    assert len(root_links) == len(certificate['roots'])
    for token in range(1 << len(free)):
        root_state = root(token)
        if token in root_links:
            check_link(root_state, *root_links[token])
        else:
            words, fuel, history = root_state
            assert not separates(words) or any(excludes(words, fuel, history, b) for b in certificate['bounds'])

    links = closed = 0
    for (words, fuel, history), data in zip(states, certificate['nodes']):
        listed = {token: (dest, sym) for token, dest, sym in data['links']}
        assert len(listed) == len(data['links'])
        cuts = [certificate['bounds'][p] for p in data['closing_bounds']]
        seen = set()
        if fuel:
            for i, j in itertools.combinations(range(len(words)), 2):
                for op, value in enumerate(candidates(words[i], words[j], mask)):
                    if not value or value in words:
                        continue
                    assert value != goal
                    for keep in range(4):
                        if len(words) - 1 + (keep & 1) + (keep >> 1) > fuel:
                            continue
                        token = (i << 8) | (j << 4) | (op << 2) | keep
                        nxt, budget, trace = advance(words, fuel, history, token, mask)
                        if token in listed:
                            check_link((nxt, budget, trace), *listed[token])
                            links += 1
                            seen.add(token)
                        else:
                            assert not separates(nxt) or any(excludes(nxt, budget, trace, cut) for cut in cuts)
                            closed += 1
        assert seen == listed.keys()
    return {'mask': mask, 'symmetries': len(syms), 'nodes': len(states), 'roots': len(root_links),
            'verified_links': links, 'verified_local_closures': closed}


if __name__ == '__main__':
    p = Path(__file__).parent
    results = [verify(r) for r in json.loads((p / 'reduced-heavy.json').read_text())]
    print('verified', len(results), 'masked certificates,',
          sum(r['nodes'] for r in results), 'nodes,',
          sum(r['verified_links'] for r in results), 'links,',
          sum(r['verified_local_closures'] for r in results), 'local closures')
    (p / 'verified-heavy.json').write_text(json.dumps(results, indent=2) + '\n')
