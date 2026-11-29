from hashlib import sha256
from pathlib import Path
import json
import sys

stage = Path(__file__).resolve().parent
sys.path.insert(0, str(stage.parent))
from make_six_input_binary_proof import LIMITS, REFERENCE, conditions, prune_repeated_wires, split_operations

columns = json.loads((stage / "sample.json").read_text())[0]["columns"]
mask = 2**64 - 1
roots = sorted({w for w in columns if 0 < w < mask})
c0, c1, c2, c3, _, c5 = columns
flipped = [mask ^ c0, mask ^ c3, mask ^ c1, mask ^ c2, 0, mask ^ c5]
swap = [0, 2, 1, 3, 5, 4]
table = 4276677320 * 2**32 + 3940608128
terms = tuple(i for i in range(64) if table >> i & 1
              and all(not (table >> (i ^ (1 << j)) & 1) for j in range(6) if i >> j & 1))

prefix = REFERENCE.read_text().split("\nend CoreSearch\n", 1)[0] + "\nend CoreSearch\n"
prefix = prefix.replace("L_meta_34908_aux", "L_meta_48502_bounds").replace("Fin 8", "Fin 6")
prefix = split_operations(prune_repeated_wires(prefix))

declarations = f"""
def target : F := fun x =>
  Nat.testBit (4276677320 * 2 ^ 32 + 3940608128) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

theorem CoreSearch.lower_polar {{n : ℕ}} {{f : F}} {{g : W}} (columns roots : List W)
    (polarity : g = goal ∨ g = ~~~goal) (distinct : roots.Nodup)
    (rooted : ∀ i : Fin 6, holds roots.toFinset (columns.getD i.val 0))
    (sample : Rep (point columns) f g)
    (reject : replay n (roots.map BitVec.toNat) = false) : Low (n + 1) f := by
  intro k p
  by_contra! small
  have nonzero : g ≠ 0 := by rcases polarity with rfl | rfl <;> decide
  have nonone : g ≠ ~~~0 := by rcases polarity with rfl | rfl <;> decide
  have opposite : ~~~g = goal ∨ ~~~g = ~~~goal := by
    rcases polarity with rfl | rfl
    · exact .inr rfl
    · exact .inl (BitVec.not_not _)
  have repr : ∀ u ∈ stock, ∃ w, Rep (point columns) u w ∧ holds roots.toFinset w := by
    rintro u ⟨i, rfl⟩
    exact ⟨columns.getD i.val 0, fun _ => rfl, rooted i⟩
  have h := project_prog nonzero nonone p sample roots.toFinset repr
  have bound : k ≤ n := by omega
  have yes : search n roots = true := by
    rcases h with h | h
    · exact search_complete polarity n roots distinct (build_extend h bound)
    · exact search_complete opposite n roots distinct (build_extend h bound)
  rw [← replay_eq, reject] at yes
  contradiction

def sampleRoots : List CoreSearch.W := {roots}
"""
replay = []
for i in range(10):
    for j in range(4):
        replay.append(f"""{LIMITS}theorem replaySlice{i}Op{j} :
    CoreSearch.replayOpSlice 8 (sampleRoots.map BitVec.toNat) {i} {j} = false := by
  decide +kernel
""")
    cases = "\n".join(f"  · exact replaySlice{i}Op{j}" for j in range(4))
    replay.append(f"""theorem replaySlice{i} :
    CoreSearch.replaySlice 8 (sampleRoots.map BitVec.toNat) {i} = false := by
  apply CoreSearch.replayOpSlices
  intro j hj
  interval_cases j
{cases}
""")
cases = "\n".join(f"  · exact replaySlice{i}" for i in range(10))
replay.append(f"""theorem sample_reject : CoreSearch.replay 8 (sampleRoots.map BitVec.toNat) = false := by
  apply CoreSearch.replay_split (m := 10) (by decide +kernel) (by decide +kernel)
  intro i hi
  interval_cases i
{cases}
""")

uses = [("four_false", 4, "false", columns), ("four_true", 4, "true", flipped),
        ("five_false", 5, "false", [columns[j] for j in swap]),
        ("five_true", 5, "true", [flipped[j] for j in swap])]
conclusions = []
for name, i, bit, col in uses:
    goal = "CoreSearch.goal" if bit == "false" else "~~~CoreSearch.goal"
    polarity = "Or.inl rfl" if bit == "false" else "Or.inr rfl"
    conclusions.append(f"""{LIMITS}theorem cofactor_{name} :
    Low 9 (rs {i} {bit} target) := by
  exact CoreSearch.lower_polar (n := 8) (g := {goal})
    {col} sampleRoots ({polarity}) (by decide +kernel)
    (by intro j; fin_cases j <;> unfold CoreSearch.holds <;> decide +kernel)
    (by unfold CoreSearch.Rep; decide +kernel) sample_reject
""")
for i, name in [(4, "four"), (5, "five")]:
    conclusions.append(f"""{LIMITS}theorem binary_lower_pin_{name} : Low 11 target :=
  two {i} {conditions(terms, i, False)} {conditions(terms, i, True)}
    cofactor_{name}_false cofactor_{name}_true
""")

gates = [('and',1,2),('or',1,2),('and',3,7),('and',5,8),('and',4,9),('or',6,10),('or',1,3),
         ('and',5,12),('or',2,3),('or',4,8),('and',14,15),('or',13,16),('and',0,17),
         ('or',11,18),('or',0,17),('and',19,20)]
wires = [sum(1 << p for p in range(64) if p >> i & 1) for i in range(6)]
for op, a, b in gates:
    wires.append(wires[a] & wires[b] if op == "and" else wires[a] | wires[b])
assert wires[21] == table
gate_text = ",\n    ".join(f"⟨.{op}, [{a}, {b}]⟩" for op, a, b in gates)
conclusions.append(f"""
theorem small_circuit_is_monotone (C : Circuit)
    (basis : ∀ g ∈ C.gates, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2)
    (small : C.size ≤ 11) (computes : ∀ x : X, C.eval (List.ofFn x) = target x) :
    Monotone2 C := by
  obtain ⟨gs, out⟩ := C
  exact all_not_not binary_lower_pin_four gs out basis small computes

def witness : Circuit :=
  ⟨[{gate_text}], 21⟩

{LIMITS}theorem monotone_upper :
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ 16 ∧ ∀ x : X, C.eval (List.ofFn x) = target x :=
  ⟨witness, by simp [Monotone2, witness], by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_48502_bounds
""")
names = ("cofactor_four_false", "cofactor_four_true", "cofactor_five_false", "cofactor_five_true",
         "binary_lower_pin_four", "binary_lower_pin_five", "small_circuit_is_monotone", "monotone_upper")
checks = "\n".join(f"#print axioms PEqualNP.Outside.L_meta_48502_bounds.{n}" for n in names)
source = prefix + declarations + "\n".join(replay) + "\n".join(conclusions) + "\n" + checks + "\n"
(stage / "Audit.lean").write_text(source)
print(sha256(source.encode()).hexdigest())
