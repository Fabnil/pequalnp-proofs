"""Assemble the checked circuit construction and the new certificate proof."""
import json
from pathlib import Path
import subprocess
import sys

tmp = Path(__file__).resolve().parent
suite = tmp.parent
root = "PEqualNP.Outside.L_meta_4975"
subprocess.run([sys.executable, "-B", str(tmp / "build_4975_witness.py")], check=True)
witness = (tmp / "L4975Witness.lean").read_text()
assert witness.endswith(f"\nend {root}\n")
witness = witness.removesuffix(f"\nend {root}\n")


def local_part(path, name=None):
    source = path.read_text()
    source = "\n".join(line for line in source.splitlines()
                       if not line.startswith(("import ", "#print ")))
    if name is not None:
        source = source.replace(f"namespace {root}.{name}", f"namespace {name}")
        source = source.replace(f"end {root}.{name}", f"end {name}")
    return source


trim = local_part(tmp / "desk-roadmap14.6920s7yx/L4975CertificateTrim.lean", "CertificateTrim")
trace = local_part(tmp / "line-resolution-agent/FalseCertificates4975.lean", "Certificate")
program = local_part(tmp / "line-resolution-agent/ProgramCertificates4975.inc", "Refute2003")
cover = local_part(tmp / "cover-minimal-4975/MinimalCover4975.lean")
transfer = (tmp / "CertificateLift4975.inc").read_text().replace(f"namespace {root}\n", "", 1)
transfer = transfer.removesuffix(f"\nend {root}\n")
main = (tmp / "CertificateMain4975.inc").read_text()

gap = json.loads((suite / "runs/L-meta-4975.json").read_text())["gap"]
assert gap["id"] == "L-meta-4975" and gap["module"] == root
stmt = gap["statement"].strip()
parts = [
    witness, trim, trace, program, cover, transfer, f"def Claim : Prop :=\n  {stmt}",
    main, f"end {root}", f"theorem {root} :\n  {stmt} :=\n  {root}.solveCertificateClaim",
]
candidate = "\n\n".join(part.strip("\n") for part in parts) + "\n"
path = tmp / "L_meta_4975.lean"
path.write_text(candidate)
print(f"{len(candidate.encode())} bytes")
