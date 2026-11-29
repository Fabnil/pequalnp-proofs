"""Elaborate a local proof with a bounded resource use."""

from pathlib import Path
import os
import signal
import subprocess
import sys
import time

root = Path(__file__).resolve().parents[2]
source = Path(sys.argv[1]).resolve()
name = sys.argv[2]
scratch = source.with_name(source.stem + ".diagnostic.lean")
scratch.write_text(source.read_text() + f"\n#print axioms {name}\n")
logfile = root / ".pnp-local/runs" / (source.stem + ".log")
lean_root = root / "pequalnp-proofs/lean"
started = time.monotonic()
peak_kib = 0
with logfile.open("w") as log:
    command = [str(root / ".pnp-local/bin/lean-local"), "lake", "env", "lean", "-j", "1",
               os.path.relpath(scratch, lean_root)]
    process = subprocess.Popen(command, cwd=lean_root, stdout=log, stderr=log, start_new_session=True)
    while process.poll() is None:
        time.sleep(0.65)
        rows = [tuple(map(int, line.split())) for line in subprocess.check_output(
            ["/bin/ps", "-A", "-o", "pid=,ppid=,rss="], text=True
        ).splitlines()]
        children = {process.pid}
        while True:
            known = children | {pid for pid, ppid, _ in rows if ppid in children}
            if known == children:
                break
            children = known
        peak_kib = max(peak_kib, sum(rss for pid, _, rss in rows if pid in children))
        if peak_kib > 10_800_000 or time.monotonic() - started > 240:
            if process.poll() is None:
                os.killpg(process.pid, signal.SIGTERM)
            print("Stopped at the resource limit", flush=True)
            break
    code = process.wait()
print("Lean exit", code, "seconds", round(time.monotonic() - started, 2), "peak KiB", peak_kib)
for line in logfile.read_text().splitlines():
    if "error:" in line or "depends on axioms" in line:
        print(line[:275])
raise SystemExit(code)
