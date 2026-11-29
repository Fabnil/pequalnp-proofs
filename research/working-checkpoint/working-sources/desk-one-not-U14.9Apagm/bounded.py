from pathlib import Path
import json
import os
import signal
import subprocess
import sys
import time

seconds=float(sys.argv[1])
rss_budget=int(sys.argv[2])*1024
log=Path(sys.argv[3])
command=sys.argv[4:]
with log.open("wb") as out:
    start=time.monotonic()
    proc=subprocess.Popen(command,stdout=out,stderr=subprocess.STDOUT,start_new_session=True)
    peak=0
    reason="returned"
    while proc.poll() is None:
        if time.monotonic()-start>=seconds:
            reason="wall time cap"
            os.killpg(proc.pid,signal.SIGKILL)
            break
        stats=subprocess.run(["ps","-axo","pgid=,rss="],capture_output=True,text=True,check=False).stdout
        rss=sum(int(row[1]) for line in stats.splitlines() if (row:=line.split())
                and len(row)==2 and row[0]==str(proc.pid) and row[1].isdecimal())
        peak=max(peak,rss)
        if rss>rss_budget:
            reason="RSS cap"
            os.killpg(proc.pid,signal.SIGKILL)
            break
        time.sleep(0.16)
    status=proc.wait()
stats=dict(reason=reason, exit=status, seconds=round(time.monotonic()-start,2), peak_rss_kib=peak)
print(json.dumps(stats),flush=True)
print(log.read_text(errors="replace")[-5000:],end="")
Path(str(log)+".json").write_text(json.dumps(stats))
sys.exit(0 if status==0 else 1)
