import json
from pathlib import Path

folder = Path('.pnp-local/tmp')
banks = Path('.pnp-local/runs')
rectangles = json.loads((banks / 'plane21-local-cover-all.json').read_text())
bad = {0, 5, 7, 17, 20}
cells = [(i, j) for i in range(21) for j in range(21) if (j - i) % 21 not in bad]
actions = {
    'collineation': lambda i, j: (8 * i % 21, (8 * j + 7) % 21),
    'duality': lambda i, j: (-j % 21, -i % 21),
}

for name, action in actions.items():
    orbit_keys = sorted({min((i, j), action(i, j)) for i, j in cells})
    key_id = {key: k for k, key in enumerate(orbit_keys)}
    cell_orbit = {(i, j): key_id[min((i, j), action(i, j))] for i, j in cells}
    weights = [1 << k for k in range(len(orbit_keys))]
    by_mask = {}
    for rows, cols in rectangles:
        mask = 0
        for i in rows:
            for j in cols:
                mask |= weights[cell_orbit[i, j]]
        by_mask.setdefault(mask, (rows, cols))

    instances = list(by_mask)
    seed = []
    uncovered = (1 << len(orbit_keys)) - 1
    for _ in range(7):
        k = max(range(len(instances)), key=lambda i: bin(instances[i] & uncovered).count('1'))
        seed.append(k)
        uncovered &= ~instances[k]
    with (folder / f'plane21-order-two-{name}.txt').open('w') as f:
        print(len(orbit_keys), len(instances), len(seed), file=f)
        for mask in instances:
            ids = [i for i, weight in enumerate(weights) if mask & weight]
            print(len(ids), *ids, file=f)
        print(*seed, file=f)
    (folder / f'plane21-order-two-{name}.json').write_text(json.dumps([by_mask[i] for i in instances]))
    print(name, 'orbit cells', len(orbit_keys), 'choices', len(instances), 'uncovered by greedy', bin(uncovered).count('1'))
