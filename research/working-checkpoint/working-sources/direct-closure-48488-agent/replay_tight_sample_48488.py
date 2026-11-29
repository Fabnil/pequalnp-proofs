"""Build a short 48488 replay using real trace entries and their existing annotations."""
import argparse
import json
from pathlib import Path

from tight_read_once_48488 import HERE, IMPORTS


def sample_nodes():
    costs = json.loads((HERE / "48488-tight-read-once-metrics.json").read_text())
    result = []
    for width in range(5, 10):
        rows = [row for row in costs if len(row[2]) == width]
        result.append(rows[len(rows) // 2][1])
    return result


def emit(source, kind, nodes):
    text = source.read_text().split("\nset_option maxHeartbeats 0 in\ntheorem cert_roots ", 1)[0]
    text = text.replace("import PEqualNP.Defs\n", IMPORTS, 1)
    check = "cert_check"
    if kind != "legacy":
        text += "\n\n" + (HERE / "ReadOnceRowsF48488.inc").read_text()
        run = "roPassRows"
        if kind == "group":
            text += "\n" + (HERE / "ReadOnceGroupsF48488.inc").read_text()
            run = "roGroupPass"
        text += f"""
def roReplay (i : Nat) : Bool := match cert_trace i with
  | none => false
  | some (cap, ws, _) => forceW (lenN ws) fun length =>
    bsel (Nat.beq length (Nat.add cap 1))
      (!{run} length ws cert_goal (Nat.xor cert_mask cert_goal)) false
"""
        check = "roReplay"
    for node in nodes:
        text += f"\nset_option maxHeartbeats 0 in\ntheorem sample_{node} : {check} {node} = true := by decide +kernel\n"
    return text + "\nend PEqualNP.Outside.L_meta_48488\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("kind", choices=("legacy", "raw", "group"))
    parser.add_argument("output", type=Path)
    parser.add_argument("--source", type=Path, default=HERE / "L48488FastPlus20k.lean")
    parser.add_argument("--idx", type=int, nargs="+")
    args = parser.parse_args()
    chosen = args.idx if args.idx is not None else sample_nodes()
    args.output.write_text(emit(args.source, args.kind, chosen))
    print("sample", ",".join(map(str, chosen)))
