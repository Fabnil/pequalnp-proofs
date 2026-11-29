"""Run the project check inside the existing local Lean sandbox with a resource cap."""

import argparse
import os
from pathlib import Path
import re
import signal
import subprocess
import time


def resident_tree(pid):
    rows = [tuple(map(int, line.split())) for line in subprocess.check_output(
        ['/bin/ps', '-A', '-o', 'pid=,ppid=,rss='], text=True).splitlines()]
    tree = {pid}
    while (expanded := tree | {child for child, parent, _ in rows if parent in tree}) != tree:
        tree = expanded
    return sum(rss for child, _, rss in rows if child in tree)


def check(unit, seconds):
    root = Path(__file__).resolve().parents[2]
    env = os.environ.copy()
    env['PATH'] = str(root / '.pnp-local/bin/desk-tools') + ':' + env['PATH']
    start = time.monotonic()
    peak = 0
    with (root / f'.pnp-local/runs/check-{unit.removeprefix("L-meta-")}.log').open('wb') as log:
        proc = subprocess.Popen(['tools/pnp.sh', 'check', unit], cwd=root / 'pequalnp-proofs',
                                env=env, stdout=log, stderr=subprocess.STDOUT, start_new_session=True)
        while proc.poll() is None:
            time.sleep(.75)
            peak = max(peak, resident_tree(proc.pid))
            if peak <= 10_500_000 and time.monotonic() - start <= seconds:
                continue
            if proc.poll() is None:
                os.killpg(proc.pid, signal.SIGTERM)
                try:
                    proc.wait(timeout=8)
                except subprocess.TimeoutExpired:
                    os.killpg(proc.pid, signal.SIGKILL)
            print('Stopped at the resource limit', flush=True)
            break
        code = proc.wait()
    print(unit, 'check', code, 'peak KiB', peak, 'seconds', round(time.monotonic() - start, 1))
    return code


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('unit')
    parser.add_argument('--seconds', type=int, default=220)
    args = parser.parse_args()
    if not re.fullmatch(r'L-meta-[0-9]+', args.unit):
        parser.error('Expected a circuit unit ID')
    raise SystemExit(check(args.unit, args.seconds))
