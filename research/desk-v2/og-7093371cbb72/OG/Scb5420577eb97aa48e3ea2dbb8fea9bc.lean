import Mathlib.Basic.ExistsUnique

theorem OG.Scb5420577eb97aa48e3ea2dbb8fea9bc :
    ∀ (xs : List Bool), true ∈ xs → ∃! z : Bool, xs.foldr (fun hit next => !(hit || next)) z = z := by
  intro xs hits
  have constant (a b : Bool) : xs.foldr (fun hit next => !(hit || next)) a =
      xs.foldr (fun hit next => !(hit || next)) b := by
    induction xs with
    | nil => simp at hits
    | cons x xs ih =>
      rcases List.mem_cons.mp hits with h | h
      · subst x
        rfl
      · rw [List.foldr_cons, List.foldr_cons, ih h]
  refine ⟨xs.foldr (fun hit next => !(hit || next)) false, constant _ _, ?_⟩
  intro z hz
  exact hz.symm.trans (constant z false)
