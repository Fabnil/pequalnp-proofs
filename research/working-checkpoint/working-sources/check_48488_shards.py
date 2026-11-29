"""Kernel-check the exact proof in bounded groups and link the resulting modules."""

import argparse
import hashlib
import re
import subprocess
import time
from pathlib import Path


MODULE = "PEqualNP.Outside.L_meta_48488"
ROW = re.compile(r"(?m)^set_option maxHeartbeats 0 in\ntheorem row(\d+) :")


def split_proof(source, group_size):
    chunks = {}
    prefix = "Pnp48488Common"
    first = source.index("theorem cert_nodes :")
    top = source[:first]
    rows = list(ROW.finditer(top))
    assert rows and int(rows[0][1]) == 0
    chunks[prefix] = top[:rows[0].start()] + "\nend " + MODULE + "\n"
    dependents = []
    for i in range(0, len(rows), group_size):
        cut = min(i + group_size, len(rows))
        start = rows[i].start()
        stop = rows[cut].start() if cut < len(rows) else len(top)
        name = f"Pnp48488Rows{i:03d}"
        chunks[name] = f"import {prefix}\n\nnamespace {MODULE}\n\n" + top[start:stop] + f"\nend {MODULE}\n"
        dependents.append(name)
    last = "Pnp48488Final"
    chunks[last] = ("".join(f"import {name}\n" for name in dependents) + f"\nnamespace {MODULE}\n\n" +
                    source[first:] + f"\n#print axioms {MODULE}\n")
    return chunks


def compile_one(wrapper, directory, name, memory):
    src = directory / f"{name}.lean"
    obj = directory / f"{name}.olean"
    if (directory / f"{name}.ok").exists() and obj.is_file():
        return
    args = [str(wrapper), "lake", "env", "/bin/bash", "-c",
            'export LEAN_PATH="$1:${LEAN_PATH:-}"\nshift\nexec lean "$@"', "pnp-check", str(directory),
            "-j1", f"-M{memory}", f"--root={directory}", "-o", str(obj), str(src)]
    started = time.monotonic()
    log = directory / f"{name}.log"
    with log.open("w") as fp:
        result = subprocess.run(args, stdout=fp, stderr=subprocess.STDOUT, check=False)
    if result.returncode:
        print(f"{name}: exit {result.returncode}", flush=True)
        for line in log.read_text().splitlines()[-16:]:
            print(line[:250])
        raise SystemExit(1)
    (directory / f"{name}.ok").touch()
    print(f"{name}: {time.monotonic() - started:.2f}s", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("proof", type=Path)
    parser.add_argument("--blocks", type=int, default=24, help="rows of block theorems per shard")
    parser.add_argument("--memory", type=int, default=4200)
    parser.add_argument("--prepare-only", action="store_true")
    args = parser.parse_args()
    source = args.proof.read_text()
    digest = hashlib.sha256(source.encode()).hexdigest()[:12]
    parts = split_proof(source, args.blocks)
    root = Path(__file__).resolve().parent
    directory = root / f"48488-shards-{digest}-{args.blocks}"
    directory.mkdir(exist_ok=True)
    for name, code in parts.items():
        p = directory / f"{name}.lean"
        if not p.exists():
            p.write_text(code)
        else:
            assert p.read_text() == code
    print(f"{len(parts)} modules in {directory}", flush=True)
    if args.prepare_only:
        return
    wrapper = root.parent / "bin" / "lean-local"
    for name in parts:
        compile_one(wrapper, directory, name, args.memory)
    for line in (directory / "Pnp48488Final.log").read_text().splitlines():
        if "depends on axioms" in line:
            print(line)


if __name__ == "__main__":
    main()
