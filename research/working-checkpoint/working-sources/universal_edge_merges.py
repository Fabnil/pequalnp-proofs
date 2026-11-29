"""Search for a short program shared by every vertex cover of a small plane subgraph."""

from argparse import ArgumentParser
from itertools import combinations
import json
from pathlib import Path
from time import monotonic


def each_submask(mask):
    yield mask
    part = mask
    while part:
        part = (part - 1) & mask
        yield part


def minimal_covers(edges):
    vertices = max(max(e) for e in edges) + 1
    tests = [1 << a | 1 << b for a, b in edges]
    covers = []
    for cover in range(1 << vertices):
        if all(cover & e for e in tests):
            private = 0
            for e in tests:
                meeting = cover & e
                if meeting & (meeting - 1) == 0:
                    private |= meeting
            if private == cover:
                covers.append(cover)
    return covers


def initial(edges, covers):
    stars = {}
    for i, (u, v) in enumerate(edges):
        stars[u] = stars.get(u, 0) | 1 << i
        stars[v] = stars.get(v, 0) | 1 << i
    masks = [0] * (1 << len(edges))
    for i, cover in enumerate(covers):
        for v, star in stars.items():
            if cover >> v & 1:
                for sub in each_submask(star):
                    masks[sub] |= 1 << i
    return tuple(masks)


class Search:
    def __init__(self, edges, seconds):
        self.edges = edges
        self.covers = minimal_covers(edges)
        self.all_covers = (1 << len(self.covers)) - 1
        self.full = (1 << len(edges)) - 1
        self.subsets = [tuple(each_submask(mask)) for mask in range(self.full + 1)]
        self.moves = []
        for result in range(3, self.full + 1):
            for a in self.subsets[result]:
                b = result ^ a
                if 0 < a < b:
                    self.moves.append((a, b, result))
        self.finishes = [(a, b) for a, b, result in self.moves if result == self.full]
        self.moves.sort(key=lambda triple: bin(triple[2]).count('1'), reverse=True)
        self.size = [bin(mask).count('1') for mask in range(self.full + 1)]
        self.reached = {}
        self.calls = 0
        self.until = monotonic() + seconds

    def find(self, state, remaining):
        self.calls += 1
        if self.calls % 128 == 0 and monotonic() >= self.until:
            raise TimeoutError
        solved = state[self.full]
        if solved == self.all_covers:
            return []
        if remaining == 0 or self.reached.get(state, -1) >= remaining:
            return None
        self.reached[state] = remaining
        for a, b in self.finishes:
            if (state[a] & state[b]) | solved == self.all_covers:
                return [(a, b)]
        if remaining == 1:
            return None

        needed = self.all_covers ^ solved
        enough_size = 0
        for mask in range(1, self.full):
            if self.size[mask] * (remaining + 1) >= len(self.edges):
                enough_size |= state[mask]
        if needed & ~enough_size:
            return None

        signatures = set()
        for a, b, result in self.moves:
            new = state[a] & state[b] & ~state[result] & needed
            if not new or (result, new) in signatures:
                continue
            signatures.add((result, new))
            updated = list(state)
            for sub in self.subsets[result]:
                updated[sub] |= new
            answer = self.find(tuple(updated), remaining - 1)
            if answer is not None:
                return [(a, b)] + answer
        return None

    def verify(self, commands):
        state = list(initial(self.edges, self.covers))
        for a, b in commands:
            active = state[a] & state[b]
            for subset in self.subsets[a | b]:
                state[subset] |= active
        assert state[self.full] == self.all_covers
        assert len(commands) < len(self.edges) - 1


def cycle(n):
    return [(i, (i + 1) % n) for i in range(n)]


def examples():
    for n in range(3, 9):
        yield f'path-{n}', [(i, i + 1) for i in range(n)]
    for n in [6, 8]:
        yield f'cycle-{n}', cycle(n)
    for a, b in combinations(range(6), 2):
        if a == 0:
            yield f'cycle-6-leaves-{a}-{b}', cycle(6) + [(a, 6), (b, 7)]
    yield 'cycle-6-two-leaves-same', cycle(6) + [(0, 6), (0, 7)]
    yield 'cycle-6-one-leaf', cycle(6) + [(0, 6)]
    yield 'theta-3-3-3', [(0, a) for a in [2, 4, 6]] + [(2, 3), (4, 5), (6, 7)] + [(a, 1) for a in [3, 5, 7]]


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('out', type=Path)
    parser.add_argument('--seconds', type=float, default=2.0)
    parser.add_argument('--case')
    args = parser.parse_args()
    for name, edges in examples():
        if args.case is not None and args.case != name:
            continue
        trial = Search(edges, args.seconds)
        try:
            proof = trial.find(initial(edges, trial.covers), len(edges) - 2)
        except TimeoutError:
            print(name, 'timeout', trial.calls, flush=True)
            continue
        if proof is None:
            print(name, 'no saving', trial.calls, flush=True)
            continue
        trial.verify(proof)
        args.out.write_text(json.dumps(dict(name=name, edges=edges, moves=proof), indent=2) + '\n')
        print(name, 'VERIFIED SAVING', len(proof), flush=True)
        return


if __name__ == '__main__':
    main()
