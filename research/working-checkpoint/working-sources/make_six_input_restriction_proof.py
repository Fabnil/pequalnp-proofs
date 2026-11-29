"""Render a Desk proof from one essential-input restriction and a matching circuit."""
from pathlib import Path
import argparse
import json
import re

def restricted_value(table, assignment, fixed_input, fixed_value, order):
    full = (assignment << 1) + fixed_value  # Set the bits directly below.
    full = 0
    new_bits = assignment | (fixed_value << 5)
    for i, j in enumerate(order):
        full |= ((new_bits >> j) & 1) << i
    assert order[fixed_input] == 5
    return (table >> full) & 1

def render(target, row, index):
    records = [c for c in target["candidates"] if c[0] == 1]
    _, pin, b, data, _ = records[index]
    k, _, donor, _, mask, minor_order, headline = data
    assert headline.startswith("theorem base")
    number = int(target["id"].rsplit("-",1)[1])
    module = f"PEqualNP.Outside.L_meta_{number}"
    stage_file = f"lean/PEqualNP/Outside/L_meta_{number}.lean"
    assert row["module"] == module and row["file"] == stage_file
    assert row["imports"] == ["PEqualNP.Defs"]
    proof_text = row["statement"]
    assert not re.search(r"\b(?:import|namespace|theorem|axiom|unsafe)\b",proof_text)
    table = target["table"]
    hi, lo = divmod(table, 2 ** 32)
    title = f"{hi} * 2 ^ 32 + {lo}"
    assert title in proof_text
    gates, out = target["circuit"], target["output"]
    size = len(gates)
    assert k+1==size
    order = list(minor_order)
    order.insert(pin, 5)
    calculated = [sum(restricted_value(table, x, pin, val, order) << x for x in range(32)) for val in (0,1)]
    assert calculated[b]==mask and calculated[0]!=calculated[1]
    changed = next(x for x in range(32) if (calculated[0]>>x&1)!=(calculated[1]>>x&1))
    root = Path(".pnp-local/tmp")
    template = (root/"L-meta-37207.donor-import-ready.lean").read_text()
    base = template[:template.index("end Transfer")+len("end Transfer")]
    base = re.sub(r"^import PEqualNP\.Outside\..*\n","",base,flags=re.M)
    base = "import Mathlib.Data.Tree.Basic\n" + base
    base = base.replace("PEqualNP.Outside.L_meta_37207",module)
    donor_code = Path(f"pequalnp-proofs/lean/PEqualNP/Outside/{donor}.lean").read_text()
    donor_code = donor_code.split(f"namespace PEqualNP.Outside.{donor}\n",1)[1].split("\nnamespace Restrict",1)[0].strip()
    assert "theorem base : " in donor_code and f"Nat.testBit {mask} " in donor_code
    assert len(re.findall(r"^namespace ",donor_code,re.M))==len(re.findall(r"^end \w+",donor_code,re.M))
    body = ",\n   ".join(f"⟨.{op}, [{a}, {v}]⟩" for op, a, v in gates)
    inputs = ", ".join(map(str,order))
    valuation = " + ".join(f"(if x {i} then {1 << i} else 0)" for i in range(5))
    value = "true" if b else "false"
    return f"""{base}

namespace Donor

-- The following five-input bound uses the kernel-checked certificate of {donor}.
{donor_code}

end Donor

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def target (x : Fin 6 → Bool) : Bool :=
  Nat.testBit ({title}) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

def inputOrder : Fin 6 → Fin 6 := ![{inputs}]

def permuted (x : Fin 6 → Bool) : Bool := target (x ∘ inputOrder)

def reduced (x : Fin 5 → Bool) : Bool := Nat.testBit {mask} ({valuation})

theorem dependsOnLast : ∃ x : Fin 6 → Bool,
    permuted (Function.update x (Fin.last 5) (!x (Fin.last 5))) ≠ permuted x := by
  refine ⟨Fin.snoc (fun i => ({changed} : ℕ).testBit i.val) false, ?_⟩
  decide +kernel

theorem nonconstant : ∃ x y : Fin 5 → Bool,
    permuted (Fin.snoc x {value}) ≠ permuted (Fin.snoc y {value}) := by
  refine ⟨fun _ => false, fun _ => true, ?_⟩
  decide +kernel

set_option maxRecDepth 12000 in
theorem cofactor : (fun x : Fin 5 → Bool => permuted (Fin.snoc x {value})) = reduced := by
  apply funext
  decide +kernel

theorem lowerBound {{s : ℕ}} (fit : HasCircuitSize 6 target s) : {size} ≤ s := by
  by_contra! small
  obtain ⟨C, legal, bound, agreement⟩ := fit
  have capped : HasCircuitSize 6 target {k} := ⟨C, legal, by omega, agreement⟩
  have relabeled : HasCircuitSize 6 permuted {k} :=
    CircuitHelpers.PermInputs.relabel_size inputOrder target _ capped
  have restricted := CircuitHelpers.gate_elim 5 permuted {value} {k-1}
    dependsOnLast nonconstant relabeled
  rw [cofactor] at restricted
  have contradiction := Donor.base {k-1} restricted
  omega

def witness : Circuit := ⟨[{body}], {out}⟩

theorem witnessMono : Monotone2 witness := by
  simp [Monotone2, witness]

theorem witnessSize : witness.size = {size} := rfl

set_option maxRecDepth 12000 in
theorem witnessCorrect : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = target x := by
  decide +kernel

end {module}

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity {module} in
theorem {module} :
{proof_text} := by
  intro s fit
  have budget : witness.size ≤ s := by simpa only [witnessSize] using lowerBound fit
  exact ⟨witness, witnessMono, budget, witnessCorrect⟩
"""

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("unit")
    parser.add_argument("output", type=Path)
    parser.add_argument("--index", type=int, default=0)
    a = parser.parse_args()
    records=json.loads(Path(".pnp-local/runs/six-input-donor-matches.monitor-0537.json").read_bytes())
    public=json.loads(Path(f".pnp-local/public/row-{a.unit}.cofactor.json").read_bytes())
    target=next(r for r in records if r["id"]==a.unit)
    row=next(r for r in public["gaps"] if r["id"]==a.unit)
    code=render(target,row,a.index)
    assert len(code.encode())<524288
    a.output.write_text(code)
    print(a.unit,len(code.encode()),"Lean source bytes")
