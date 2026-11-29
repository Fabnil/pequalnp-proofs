from pathlib import Path
import sys
stage = Path(__file__).resolve().parent
sys.path.insert(0, str(stage.parent))
from make_six_input_binary_proof import conditions

outside = Path("pequalnp-proofs/lean/PEqualNP/Outside")
donor = (outside / "L_meta_42450.lean").read_text().split("\ndef c5_3_goal", 1)[0]
core = (outside / "L_meta_34908.lean").read_text()
opening = "PEqualNP.Outside.L_meta_48502_bounds"
accepted = opening + ".FiveInputCertificate"
donor = donor.replace("PEqualNP.Outside.L_meta_42450_aux", accepted) + f"\nend {accepted}\n"
pre = core[core.index("\nnamespace "):core.index("\nnamespace CoreSearch")]
pre = pre.replace("PEqualNP.Outside.L_meta_34908_aux", opening).replace("Fin 8", "Fin 6")
holds = core[core.index("\ndef holds "):core.index("\nprivate def natSep ")]
projection = core[core.index("\ndef columnBit "):core.index("\ntheorem root_at ")]
pre += """
namespace CoreSearch

open FiveInputCertificate (build)

abbrev W := BitVec 64
abbrev basicOps (a b : W) : Finset W :=
  (FiveInputCertificate.ops 64 a b).toFinset
"""
# The generic representation proof uses only the four binary operations.
hstart = holds.index("\ndef holds ")
hend = holds.index("\nprivate def natSep ") if "\nprivate def natSep " in holds else len(holds)
pre += holds[hstart:hend].replace("[basicOps,ops]", "[basicOps, FiveInputCertificate.ops]")
pre += projection + "\nend CoreSearch\n"
upper = (stage / "Upper.lean").read_text()
target = upper[upper.index("\ndef target : F"):upper.index("\ndef witness : Circuit")]
ending = upper[upper.index("\ndef witness : Circuit"):upper.index(f"\nend {opening}")]
body = r"""
def fullColumns : List CoreSearch.W :=
  [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0,
    0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]

open FiveInputCertificate

theorem projected_lower {f : F} {g : CoreSearch.W}
    (rows : List ℕ) (width : rows.length = 32) (range : ∀ p ∈ rows, p < 64)
    (nonzero : g ≠ 0) (nonone : g ≠ ~~~0)
    (sample : CoreSearch.Rep (CoreSearch.point fullColumns) f g)
    (goal : projS 32 rows g = c5_2_goal)
    (inputs : fullColumns.all (fun w =>
      projS 32 rows w == 0 || rows5.contains (projS 32 rows w)) = true) :
    Low 9 f := by
  intro k p
  by_contra! small
  have draw : ∀ u ∈ stock, ∃ w, CoreSearch.Rep (CoreSearch.point fullColumns) u w ∧
      CoreSearch.holds fullColumns.toFinset w := by
    rintro u ⟨i, rfl⟩
    have h : i.val < fullColumns.length := i.isLt
    refine ⟨fullColumns.getD i.val 0, fun _ => rfl, .inr (.inr ⟨_, ?_, .inl rfl⟩)⟩
    simpa only [List.mem_toFinset, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem h, Option.getD_some] using List.getElem_mem h
  have zero : c5_2_goal ≠ 0 := by decide
  have finish (w : CoreSearch.W) (eq : projS 32 rows w = c5_2_goal)
      (run : build CoreSearch.basicOps w k fullColumns.toFinset) : False := by
    obtain ⟨s, hs, restrict⟩ := compress run
    have projected := live_restrict (by decide : 0 < 32) rows width range
      (fun a b z hz => List.mem_toFinset.mp hz) eq zero restrict
    have sub : nonZeroImg (projS 32 rows) s ⊆ rows5.toFinset := by
      intro u hu
      simp only [nonZeroImg, Finset.mem_erase, Finset.mem_image] at hu
      obtain ⟨hne, v, hv, rfl⟩ := hu
      have h := List.all_eq_true.mp inputs v (List.mem_toFinset.mp (hs hv))
      simp only [Bool.or_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq] at h
      exact List.mem_toFinset.mpr (h.resolve_left hne)
    exact c5_2_no_build (build_mono_k ((Nat.sub_le _ _).trans (by omega : k ≤ 8)) (build_mono_av sub projected))
  have run := CoreSearch.project_prog nonzero nonone p sample fullColumns.toFinset draw
  rcases run with build | build
  · exact finish g goal build
  · exact finish (~~~g) ((projS_not 32 (by decide) rows width range g).trans goal) build
"""
table = 4276677320 * 2**32 + 3940608128
terms = tuple(i for i in range(64) if table >> i & 1
              and all(not (table >> (i ^ (1 << j)) & 1) for j in range(6) if i >> j & 1))
def embed(x, pin):
    return x % (1 << pin) + (x >> pin << (pin + 1))
perm = [0, 2, 3, 1, 4]
swap = [0, 2, 1, 3, 5, 4]
def reindex(x, axes):
    return sum(1 << axis for j, axis in enumerate(axes) if x >> j & 1)
judgments = []
for pin, name in [(4, "four"), (5, "five")]:
    for value in (False, True):
        literal = str(value).lower()
        g = sum(1 << x for x in range(64) if table >> ((x & ~(1<<pin)) | (value << pin)) & 1)
        rows = [embed(reindex(r, perm)^31 if value else r, 4) + (int(value) << 4) for r in range(32)]
        if pin == 5:
            rows = [reindex(r, swap) for r in rows]
        derived = sum(1 << j for j, r in enumerate(rows) if g >> r & 1)
        assert (derived ^ (2**32 - 1) if derived & 1 else derived) == 0xeac8e880
        judgments.append(f"""
set_option maxRecDepth 16000 in
theorem cofactor_{name}_{literal} : Low 9 (rs {pin} {literal} target) :=
  projected_lower (g := {hex(g)}#64) {rows}
    (by decide) (by decide) (by decide) (by decide)
    (by unfold CoreSearch.Rep; decide +kernel) (by decide +kernel) (by decide +kernel)
""")
    judgments.append(f"""
theorem binary_lower_pin_{name} : Low 11 target :=
  two {pin} {conditions(terms, pin, False)} {conditions(terms, pin, True)}
    cofactor_{name}_false cofactor_{name}_true
""")
final = r"""
theorem binary_count_lower (C : Circuit) (basis : FanInTwo C)
    (computes : ∀ x : X, C.eval (List.ofFn x) = target x) :
    11 ≤ (C.gates.filter fun g => !isNot g).length := by
  obtain ⟨gs, out⟩ := C
  have hg : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2 := basis
  obtain ⟨k, hk, p⟩ := toProg gs hg out
    (List.ofFn fun (i : Fin 6) (x : X) => x i) stock (by
      intro u hu
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hu
      exact av_mem ⟨i, rfl⟩)
  have e : rd (gs.foldl (fun w g => w ++ [gv w g])
      (List.ofFn fun (i : Fin 6) (x : X) => x i)) out = target := by
    funext x
    rw [← computes x, rd, fold_eval, List.map_ofFn]
    rfl
  rw [e] at p
  exact (binary_lower_pin_four k p).trans hk

theorem small_circuit_is_monotone (C : Circuit) (basis : FanInTwo C)
    (small : C.size ≤ 11) (computes : ∀ x : X, C.eval (List.ofFn x) = target x) :
    Monotone2 C := by
  obtain ⟨gs, out⟩ := C
  exact all_not_not binary_lower_pin_four gs out basis small computes
"""
names = ["cofactor_four_false", "cofactor_four_true", "cofactor_five_false", "cofactor_five_true",
         "binary_count_lower", "small_circuit_is_monotone", "monotone_upper"]
checks = "\n".join(f"#print axioms {opening}.{name}" for name in names)
text = donor + pre + target + body + "\n".join(judgments) + final + ending + f"\nend {opening}\n\n" + checks + "\n"
(stage / "DonorBounds.lean").write_text(text)
