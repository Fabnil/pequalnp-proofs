"""Find small covers invariant under the automorphisms of the Singer polarity."""

from collections import deque
from itertools import permutations
import heapq
import json
from pathlib import Path
import re


N = 31
FULL = (1 << N) - 1


def bits(mask):
    while mask:
        singleton = mask & -mask
        yield singleton.bit_length() - 1
        mask ^= singleton


def mask(indices):
    return sum(1 << i for i in indices)


def polar_automorphisms(neighbors):
    conic = tuple(i for i, ns in enumerate(neighbors) if i in ns)
    external = {
        frozenset(ns.intersection(conic)): i for i, ns in enumerate(neighbors)
        if len(ns.intersection(conic)) == 2
    }
    internal = {
        frozenset(ns.intersection(external.values())): i for i, ns in enumerate(neighbors)
        if not ns.intersection(conic)
    }
    assert (len(conic), len(external), len(internal)) == (6, 15, 10)
    for dest in permutations(conic):
        image = dict(zip(conic, dest))
        for label, i in external.items():
            image[i] = external[frozenset(image[j] for j in label)]
        for label, i in internal.items():
            mapped = frozenset(image[j] for j in label)
            if mapped not in internal:
                break
            image[i] = internal[mapped]
        else:
            if all({image[j] for j in ns} == neighbors[image[i]] for i, ns in enumerate(neighbors)):
                yield tuple(image[i] for i in range(N))


def subgroups(group):
    index = {g: i for i, g in enumerate(group)}
    product = [[index[tuple(g[j] for j in h)] for h in group] for g in group]
    identity = index[tuple(range(N))]
    entire = (1 << len(group)) - 1

    def generate(generators):
        present = 1 << identity
        frontier = [identity]
        for g in frontier:
            for h in generators:
                new = product[g][h]
                if not (present >> new) & 1:
                    present |= 1 << new
                    frontier.append(new)
        return present

    seen = {1 << identity}
    queue = deque([(1 << identity, ())])
    while queue:
        current, generators = queue.popleft()
        yield current
        missing = entire ^ current
        while missing:
            g = (missing & -missing).bit_length() - 1
            missing &= ~mask(product[g][h] for h in bits(current))
            new_generators = generators + (g,)
            expanded = generate(new_generators)
            if expanded not in seen:
                seen.add(expanded)
                queue.append((expanded, new_generators))


def acted(A, perm):
    return mask(perm[i] for i in bits(A))


def point_orbits(subgroup):
    unseen = FULL
    while unseen:
        point = (unseen & -unseen).bit_length() - 1
        orbit = mask({g[point] for g in subgroup})
        unseen ^= orbit
        yield orbit


def box_types(group, groups, neighbors, cell_type):
    banned = [mask(ns) for ns in neighbors]
    seen = set()
    for H in groups:
        if H.bit_count() * 19 < len(group):
            continue
        representatives = [0]
        for orbit in point_orbits([group[i] for i in bits(H)]):
            representatives += [A | orbit for A in representatives]
        for A in representatives[1:]:
            B = FULL
            for i in bits(A):
                B &= ~banned[i]
            if not B:
                continue
            A = mask(i for i, ns in enumerate(banned) if not (ns & B))
            if (A, B) in seen:
                continue
            orbit = {(acted(A, g), acted(B, g)) for g in group}
            seen.update(orbit)
            if len(orbit) > 19:
                continue
            types = 0
            for i in bits(A):
                for j in bits(B):
                    types |= 1 << cell_type[i, j]
            yield types, len(orbit), orbit


def solve(maximal_orbit_boxes, all_types):
    best_box = {}
    for types, cost, orbit in maximal_orbit_boxes:
        if types not in best_box or cost < best_box[types][0]:
            best_box[types] = cost, orbit
    candidates = list(best_box.items())
    costs = {0: 0}
    prev = {}
    queue = [(0, 0)]
    while queue:
        cost, covered = heapq.heappop(queue)
        if cost != costs[covered]:
            continue
        if covered == all_types:
            boxes = set()
            while covered:
                covered, orbit = prev[covered]
                boxes.update(orbit)
            return cost, boxes
        for new_types, (weight, orbit) in candidates:
            new = covered | new_types
            if cost + weight < costs.get(new, 1_000):
                costs[new] = cost + weight
                prev[new] = covered, orbit
                heapq.heappush(queue, (cost + weight, new))
    return None


def main():
    root = Path(__file__).resolve().parent
    statement = json.loads((root / 'L10009-live-row.json').read_text())['gaps'][0]['statement']
    rows = json.loads(re.search(r'\[[0-9, ]+\]', statement)[0])
    neighbors = [set(j for j in range(N) if row >> ((-j) % N) & 1) for row in rows]
    assert all((j in neighbors[i]) == (i in neighbors[j]) for i in range(N) for j in range(N))
    group = list(polar_automorphisms(neighbors))
    assert len(group) == 120
    zeros = {(i, j) for i, ns in enumerate(neighbors) for j in range(N) if j not in ns}
    unseen = set(zeros)
    cell_type = {}
    count = 0
    while unseen:
        i, j = min(unseen)
        orbit = {(g[i], g[j]) for g in group}
        for cell in orbit:
            cell_type[cell] = count
        unseen -= orbit
        count += 1
    groups = list(subgroups(group))
    candidates = list(box_types(group, groups, neighbors, cell_type))
    print('Automorphisms', len(group), 'subgroups', len(groups), 'cell orbits', count)
    print('Maximal box orbits with at most 19 translates', len(candidates))
    answer = solve(candidates, (1 << count) - 1)
    if answer is None:
        print('No cover by the enumerated small orbits')
        return
    cost, boxes = answer
    assert {(i, j) for A, B in boxes for i in bits(A) for j in bits(B)} == zeros
    print('Smallest invariant cover using these orbits', cost)
    if cost <= 19:
        print(sorted((A, mask((-j) % N for j in bits(B))) for A, B in boxes))


if __name__ == '__main__':
    main()
