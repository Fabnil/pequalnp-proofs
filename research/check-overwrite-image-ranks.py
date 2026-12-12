"""Exhaustive rank calculation with a free decoration bit per active state and time."""
from itertools import product
import sys


def successors(image, n, e):
    queue_mask = (1 << n) - 1
    state_count = 2 << n
    active_pairs, fixed = [], 0
    for x in range(state_count):
        if not image & (1 << x):
            continue
        c, q = x >> n, x & queue_mask
        if q >> (n - 1) == e:
            z = (c << n) + ((q << 1) & queue_mask)
            active_pairs.append((1 << z, 1 << (z + 1)))
        else:
            z = ((1 - e) << n) + c * queue_mask
            fixed |= 1 << z
    for choices in product((0, 1), repeat=len(active_pairs)):
        y = fixed
        for slot, pick in zip(active_pairs, choices):
            y |= slot[pick]
        yield y, choices


def run(n):
    images = {(1 << (2 << n)) - 1: []}
    for t in range(2 * n):
        next_images = {}
        for image, word in images.items():
            for e in (0, 1):
                for nxt, choices in successors(image, n, e):
                    if nxt not in next_images:
                        next_images[nxt] = word + [(e, choices, nxt)]
        images = next_images
        best = max(images, key=lambda q: bin(q).count("1"))
        print(n, t + 1, len(images), bin(best).count("1"), flush=True)
    print(images[best])


run(int(sys.argv[1]))
