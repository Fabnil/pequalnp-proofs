"""Replay the delayed ordered counter at both fixed forcing probes."""

from itertools import product
from pathlib import Path
from runpy import run_path


folder = Path(__file__).resolve().parent
library = folder / "check-cubic-live-transport.py"
if not library.exists():
    library = folder.parents[2] / "research" / "check-cubic-live-transport.py"
update = run_path(str(library))["update"]


def sweep(p, raw, colors):
    for color in colors:
        for _ in range(2):
            for slot in range(2 * p):
                raw = update(p, raw, int(slot >= p), color)
    return raw


def audit():
    trials = 0
    for p, total in ((4, 1), (4, 2), (8, 4), (8, 8)):
        m = 1 << (p - 1)
        base = 2 * m
        code = lambda u: 2 * (base + 2 * u)
        for rest in product((0, 1), repeat=total - 1):
            colors = (*rest, 0)
            complement = [1 ^ q for q in colors]
            count = sum(colors)
            for cutoff in range(total + 1):
                maximum_start = total - cutoff
                start_mid = sweep(p, code(maximum_start), colors)
                finish_bound = 2 * (base + 2 * (maximum_start + total) - 1) + 1
                assert sweep(p, start_mid, complement) == finish_bound
                if count >= cutoff:
                    witness_start = total - count
                    assert witness_start <= maximum_start
                    assert sweep(p, code(witness_start), colors) == code(total)
                else:
                    assert sweep(p, code(total), complement) > finish_bound
                actual_mid = sweep(p, code(0), colors)
                allowed_finish = 2 * (base + 2 * total - 1) + 1
                assert sweep(p, actual_mid, complement) == allowed_finish
                assert (actual_mid == code(cutoff)) == (cutoff == count)
                assert (sweep(p, code(cutoff), complement) == allowed_finish) == (cutoff == count)
                trials += 1
    return trials


if __name__ == "__main__":
    print("Fixed-probe threshold and equality trials with the actual letters:", audit())
