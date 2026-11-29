"""Build an accepted Lean dependency in the local workspace with a resource cap."""
from pathlib import Path
import os
import re
import signal
import subprocess
import sys
import time

root=Path(__file__).resolve().parents[2]
module=sys.argv[1]
limit=int(sys.argv[2])
max_seconds=int(sys.argv[3])
assert re.fullmatch(r"PEqualNP\.Outside\.L_meta_[0-9]+",module)
target=module.rsplit(".",1)[1]
logpath=root/".pnp-local/runs"/f"dependency-{target}.log"
start=time.monotonic()
peak=0
with logpath.open("w") as log:
    command=[str(root/".pnp-local/bin/lean-local"),"lake","build",module]
    p=subprocess.Popen(command,cwd=root/"pequalnp-proofs/lean",stdout=log,stderr=log,
                        start_new_session=True)
    while p.poll() is None:
        time.sleep(0.8)
        data=subprocess.check_output(["/bin/ps","-A","-o","pid=,ppid=,rss="],text=True)
        rows=[tuple(map(int,line.split())) for line in data.splitlines()]
        own={p.pid}
        while True:
            expanded=own|{pid for pid,parent,_ in rows if parent in own}
            if expanded==own:
                break
            own=expanded
        peak=max(peak,sum(rss for pid,parent,rss in rows if pid in own))
        if peak>limit or time.monotonic()-start>max_seconds:
            if p.poll() is None:
                os.killpg(p.pid,signal.SIGTERM)
            print("Stopped at the resource limit",flush=True)
            break
    code=p.wait()
print("Lean dependency",target,"exit",code,"seconds",round(time.monotonic()-start,2),"peak KiB",peak)
with logpath.open() as log:
    for line in log:
        if "error:" in line or "Build completed successfully" in line:
            print(line.rstrip()[:220])
raise SystemExit(code)
