from collections import deque
from itertools import product
from pathlib import Path
from runpy import run_path


HERE = Path(__file__).resolve().parent
helper = HERE / "check-symbolic-plateau.py"
if not helper.exists():
    helper = HERE.parent / "width32-plateau-carrier" / helper.name
run = run_path(str(helper))["run"]


def parity(value):
    return bin(value).count("1") % 2


def table(control, taps, phase, residue, coarse):
    feedback = [
        (residue & 1) ^ parity((residue >> 1) & slot) ^ parity(coarse & (slot >> 2))
        for slot in range(32)
    ]
    return tuple(run(x, feedback, phase, control, taps) for x in range(32))


def audit(control, taps):
    # Coarse slopes: zero, nonzero odd parity, nonzero even parity.
    labels = tuple(product(range(2), range(8), (0, 1, 3)))
    tables = {label: table(control, taps, *label) for label in labels}
    canonical = {
        (phase, residue, coarse): tuple(sorted(set(tables[phase, residue, coarse or 3])))
        for phase, residue, coarse in labels
    }
    assert all(len(points) == 3 for points in canonical.values())
    ordinary = {label for label, values in tables.items() if len(set(values)) == 3}
    initial = {(label, index_parity, canonical[label], False)
               for label, index_parity in product(ordinary, range(2))}
    seen = set(initial)
    todo = deque(initial)
    violation = False
    while todo:
        label, index_parity, points, had_bad = todo.popleft()
        old_phase = label[0]
        for target in labels:
            new_phase = target[0]
            if index_parity == 0 and old_phase == new_phase:
                continue
            outputs = tuple(tables[target][point] for point in points)
            if len(set(outputs)) < 3:
                continue
            matched_fixed = canonical[label][2 * new_phase]
            second_head = (matched_fixed >> 2) & 1
            bad = had_bad or (old_phase != new_phase and second_head != new_phase)
            if target in ordinary and bad:
                violation = True
            state = target, 1 - index_parity, outputs, bad
            if state not in seen:
                seen.add(state)
                todo.append(state)
    return len(seen), violation


def main():
    for control, taps in product(range(2), range(8)):
        count, violation = audit(control, taps)
        # The raw tap mask puts the first upper queue bit at bit two.
        assert violation == ((control, taps) == (1, 3)), (control, taps, violation)
        print(f"C={control}, taps={taps:03b}: {count} states, restoration={violation}")


if __name__ == "__main__":
    main()
