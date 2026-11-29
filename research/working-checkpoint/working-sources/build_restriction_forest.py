#!/usr/bin/env python3
"""Propose certificates for the proper restrictions used by an exhausted search."""

import argparse
import json
import subprocess
from pathlib import Path

import cofactor_reuse
from emit_restriction_forest import stock


def read_certificate(result, card, mask):
    rows = iter(result.splitlines())
    header = next(rows).split()
    table, fuel = int(header[0]), int(header[1])
    status, nodes, restrictions = header[2], int(header[4]), int(header[5])
    bounds, forest = [], []
    syms, roots = [], []
    for row in rows:
        tag, *fields = row.split()
        if tag == "bound":
            bound_mask, cost, uses = map(int, fields)
            assert mask & bound_mask == bound_mask
            bounds.append(dict(mask=bound_mask, cost=cost, uses=uses))
        elif tag == "node":
            parent, token = map(int, fields[:2])
            links = [list(map(int, s.split(","))) for s in fields[2:]]
            forest.append(dict(parent=parent, token=token, links=links))
        elif tag == "profile":
            assert "closing_bounds" not in forest[-1]
            forest[-1]["closing_bounds"] = list(map(int, fields))
        elif tag == "sym":
            perm = list(map(int, fields))
            assert sorted(perm) == list(range(64))
            syms.append(perm)
        elif tag == "root":
            roots.append(list(map(int, fields)))
        else:
            raise ValueError(f"Unknown row type {tag}")
    if status == "exhausted":
        assert len(forest) == nodes
        assert sum(b["uses"] for b in bounds) == restrictions
    result = dict(id=card, table=table, fuel=fuel, mask=mask, status=status, bounds=bounds, nodes=forest)
    if syms:
        result.update(symmetries=syms, roots=roots)
    return result, nodes


def restriction_order(bound):
    mask, cost = bound
    return bin(mask).count("1"), cost, mask


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path)
    parser.add_argument("plan", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--milliseconds", type=int, default=8000)
    parser.add_argument("--seed", type=Path, action="append", default=[])
    parser.add_argument("--reuse", action="store_true")
    args = parser.parse_args()
    search = Path(__file__).parent / "restricted_binary_search"
    root = json.loads(args.root.read_text())
    table = root["table"]
    candidates = json.loads(args.plan.read_text())[str(table)]["cuts"]
    todo = {(b["mask"], b["cost"]) for b in root["bounds"]}
    certificates = {}
    representatives = {}
    visited = set()

    def shape(mask, cost):
        if not args.reuse:
            return None
        sig = cofactor_reuse.normalized(mask, table, stock(mask))
        return None if sig is None else (sig[0], cost)

    def remember(data):
        key = data["mask"], data["fuel"] + 1
        certificates[key] = data
        if data["status"] == "exhausted" and not data.get("transfer_only"):
            sig = shape(*key)
            old = representatives.get(sig)
            if sig and (old is None or len(data["nodes"]) < len(certificates[old]["nodes"])):
                representatives[sig] = key

    for seed in args.seed:
        for data in json.loads(seed.read_text()):
            assert data["status"] == "exhausted" and data["table"] == table
            remember(data)
    while todo:
        mask, cost = max(todo, key=restriction_order)
        key = mask, cost
        todo.remove(key)
        visited.add(key)
        sig = shape(mask, cost)
        if key in certificates:
            data = certificates[key]
            if not data.get("transfer_only"):
                todo.update((b["mask"], b["cost"]) for b in data["bounds"] if (b["mask"], b["cost"]) not in visited)
                continue
        if sig in representatives:
            target = representatives[sig]
            assert target != key
            if target not in visited:
                todo.add(target)
            remember(dict(id=root["id"], table=table, mask=mask, fuel=cost - 1, status="exhausted",
                          bounds=[], nodes=[], transfer_only=True))
            print(f"{mask:#018x} B≥{cost} relabel {target[0]:#018x}", flush=True)
            continue
        cuts = [(m, c) for m, c in candidates if m != mask and m & mask == m and c < cost]
        params = [table, mask, cost - 1, len(cuts), args.milliseconds]
        params.extend(x for cut in cuts for x in cut)
        result = subprocess.run([search, "--masked-certificate"], check=True,
                                encoding="ascii", capture_output=True,
                                input=" ".join(map(str, params)) + "\n",
                                timeout=args.milliseconds / 1000 + 15)
        data, nodes = read_certificate(result.stdout, root["id"], mask)
        bounds = data["bounds"]
        print(f"{mask:#018x} B≥{cost} {data['status']} nodes={nodes} bounds={len(bounds)}", flush=True)
        remember(data)
        todo.update((b["mask"], b["cost"]) for b in bounds if (b["mask"], b["cost"]) not in visited)
    ordered = sorted(certificates, key=restriction_order)
    args.output.write_text(json.dumps([certificates[k] for k in ordered], separators=(",", ":")) + "\n")


if __name__ == "__main__":
    main()
