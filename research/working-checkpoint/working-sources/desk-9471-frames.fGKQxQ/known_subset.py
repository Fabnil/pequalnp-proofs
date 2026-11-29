"""Test an ordered subset of an existing RUP proof on all matching frames."""

import json
import subprocess

from ordered_matching_frames import (
    BEFORE_EMPTY, CNF, FULL, HERE, SOLVER, SOURCE, accepts, matching_frames,
    negated, up_counterexample,
)


def statuses(frame, sequence):
    unknown = FULL ^ (frame | negated(frame))
    return tuple(2 if c & frame else min(2, (c & unknown).bit_count()) for c in sequence)


def at_most(cnf, variables, cap):
    previous = [-cnf.top] * cap
    for x in variables:
        current = [cnf.fresh() for _ in range(cap)]
        cnf.add(-x, current[0])
        for i, before in enumerate(previous):
            cnf.add(-before, current[i])
            if i + 1 < cap:
                cnf.add(-x, -before, current[i + 1])
            else:
                cnf.add(-x, -before)
        previous = current


def main():
    proof = json.loads((SOURCE / '.pnp-local/tmp/php65-rup-accepted-trim.json').read_text())
    assert proof[-1] == 0 and all(proof[:-1])
    proof = proof[:-1]
    assert up_counterexample(proof)[0] is None
    frames = [f for i in range(4) for f in matching_frames(i)]
    assert all(accepts(frame, proof) for frame in frames)
    patterns = sorted({statuses(frame, proof) for frame in frames})
    path = HERE / 'known-subset.cnf'
    with path.open('w') as f:
        cnf = CNF(f)
        take = [cnf.fresh() for _ in proof]
        at_most(cnf, take, BEFORE_EMPTY)
        for pattern in patterns:
            dead, options = [], []
            for decision, status in zip(take, pattern):
                if status == 0:
                    dead.append(decision)
                if status == 1:
                    witness = cnf.fresh()
                    cnf.add(-witness, decision)
                    for rejected in dead:
                        cnf.add(-witness, -rejected)
                    options.append(witness)
            cnf.add(*options)
        cnf.close()
        print('family', len(frames), 'status patterns', len(patterns), 'variables', cnf.last, 'clauses', cnf.count, flush=True)
    result = subprocess.run([str(SOLVER), '-t', '8', str(path)], check=False,
                            text=True, capture_output=True, timeout=11)
    (HERE / 'known-subset.log').write_text(result.stdout + result.stderr)
    print('solver code', result.returncode, flush=True)
    if result.returncode != 10:
        return
    chosen = {int(v) for line in result.stdout.splitlines() if line.startswith('v ')
              for v in line.split()[1:] if int(v) > 0}
    short = [c for x, c in zip(take, proof) if x in chosen]
    assert len(short) <= BEFORE_EMPTY
    assert all(accepts(frame, short) for frame in frames)
    step, frame, valid = up_counterexample(short)
    report = dict(prefix=short, frames=len(frames), first_invalid=step,
                  up_counterframe=frame, verified_up_prefix=valid)
    (HERE / 'known-subset.model.json').write_text(json.dumps(report, indent=2) + '\n')
    print('lines', len(short) + 1, 'first invalid', step, flush=True)


if __name__ == '__main__':
    main()
