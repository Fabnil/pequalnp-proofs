from pathlib import Path

stage = Path(__file__).resolve().parent
original = (stage.parent / "sparse-degree/SparseBase.lean").read_text()
start = original.index("private theorem flags_plan")
before_membership = original.index("  rintro _ ⟨t,ht,rfl⟩",start)
replacement = """private theorem candidate_plan (F : Formula v m len)
    (f : (Fin v → Bool) → Fin v → Bool) :
    Build (stock F f)
      (stock F f ∪ (Set.range (pinSignal f) ∪ Set.range (clauseSignal F f))) (4 * slots v len) := by
"""
body_start = original.index("  classical\n",start)
body = original[body_start:before_membership]
body = body.replace("    le_rfl ?_ (by unfold slots; omega)","    le_rfl le_rfl (by unfold slots; omega)")
candidate = replacement + body
old_plan = original[start:body_start] + """  refine relax (candidate_plan F f) le_rfl ?_ le_rfl
"""
baseline = original[:start] + candidate + "\n" + old_plan + original[before_membership:]
seed_start = baseline.index("theorem seed {v g")
seed_end = baseline.index("\nend PEqualNP.Outside.L_meta_61135.Inputs", seed_start)
seed_body = baseline[seed_start:seed_end]
goal = seed_body.index("    Compiler.Scheduled")
prove = seed_body.index("  intro s hs", goal)
basis_wires = """theorem seed_basis_wires {v : Nat} {f : (Fin v → Bool) → Fin v → Bool} {C : Circuit}
    (tap : Fin v → Fin (v+2+C.size))
    (he : ∀ X i, (C.wires (Compiler.input X)).getD (tap i).val false = f X i) :
    ∀ signal ∈ basis f, ∃ i : Nat, i < v+2+C.size ∧
      ∀ X, (C.wires (Compiler.input X)).getD i false = signal X := by
""" + seed_body[prove:]
seed = seed_body[:prove] + "  exact seed_basis_wires tap he\n"
baseline = baseline[:seed_start] + basis_wires + "\n" + seed + baseline[seed_end:]
(stage / "SparseBase.lean").write_text(baseline.rstrip() + "\n\n" + (stage / "SparsePromiseFragment.lean").read_text())
