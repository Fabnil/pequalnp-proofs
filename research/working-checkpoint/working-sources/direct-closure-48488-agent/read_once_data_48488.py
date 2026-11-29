"""Recover the tight states and measure the partial-label checker on the existing replay."""
import argparse
from collections import Counter
from functools import lru_cache
import json
from pathlib import Path
import runpy
from time import perf_counter


HERE = Path(__file__).resolve().parent
TMP = HERE.parent
DAG = TMP.parent / "runs/L-meta-48488.restricted-quotient13-sorted.json"
REFERENCE = TMP / "desk-48488-masked-sym.j0bc7N/verify.py"


def states(path):
    info = json.loads(path.read_text())
    legacy = runpy.run_path(str(REFERENCE))
    occupied, tight = [], []
    mask = info["mask"]
    stock = legacy["stock"](mask)
    for i, row in enumerate(info["nodes"]):
        parent, token = row["parent"], row["token"]
        if parent:
            state = legacy["advance"](*occupied[parent - 1], token, mask)
        else:
            state = (tuple(w for j, w in enumerate(stock) if token >> j & 1), info["fuel"], ())
        occupied.append(state)
        if len(state[0]) == state[1] + 1:
            tight.append((i, state[0], state[1]))
    return legacy["canonical"](info["table"], mask), mask, tight


@lru_cache(maxsize=None)
def splits(words):
    result = []
    for selection in range((1 << (len(words) - 1)) - 1):
        a = [words[0]]
        b = []
        for i, word in enumerate(words[1:]):
            (a if selection >> i & 1 else b).append(word)
        result.append((tuple(a), tuple(b)))
    return result


def check(words, p, n, near):
    calls = Counter()

    def collide(ws, p, n):
        calls["collide"] += 1
        if not p or not n:
            return 0, 0
        if not ws:
            return p, n
        w, *rest = ws
        up, down = p & w, n & w
        pp, np = collide(rest, up, down)
        pm, nm = collide(rest, p ^ up, n ^ down)
        return pp | pm, np | nm

    def go(ws, p, n):
        calls["go"] += 1
        if not p or not n or len(ws) <= 1:
            return True
        one_gap = {w: collide(tuple(v for v in ws if v != w), p, n) for w in ws} if near else None
        for a, b in splits(ws):
            calls["split"] += 1
            and_ok, or_ok = True, True
            if one_gap is not None:
                rap = ran = rbp = rbn = 0
                for w in a:
                    rap |= one_gap[w][0]
                    ran |= one_gap[w][1]
                for w in b:
                    rbp |= one_gap[w][0]
                    rbn |= one_gap[w][1]
                and_ok, or_ok = not (ran & rbn), not (rap & rbp)
                if not and_ok and not or_ok:
                    continue
            calls["survived"] += 1
            ap, an = collide(a, p, n)
            bp, bn = collide(b, p, n)
            if and_ok and not an & bn and go(a, p, bn) and go(b, p, an):
                return True
            if or_ok and not ap & bp and go(a, bp, n) and go(b, ap, n):
                return True
        return False

    ok = not collide(words, p, n)[0] and go(words, p, n)
    splits.cache_clear()
    return ok, calls


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dag", type=Path, default=DAG)
    parser.add_argument("--metrics", type=Path)
    parser.add_argument("--near", action="store_true")
    args = parser.parse_args()
    t = perf_counter()
    goal, mask, tight = states(args.dag)
    totals, cost = Counter(), []
    for idx, ws, fuel in tight:
        ok, work = check(ws, goal, mask ^ goal, args.near)
        assert not ok, (idx, ws, fuel)
        totals.update(work)
        cost.append((work["collide"], idx, ws, fuel))
    if args.metrics:
        args.metrics.write_text(json.dumps(sorted(cost), separators=(",", ":")) + "\n")
    print("tight nodes", len(tight), "sizes", dict(sorted(Counter(len(row[1]) for row in tight).items())))
    print(dict(totals), "largest", max(cost), "seconds", round(perf_counter() - t, 3))


if __name__ == "__main__":
    main()
