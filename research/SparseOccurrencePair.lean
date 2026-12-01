import LinkedOccurrenceCNF
import IntervalGateCompiler

namespace PEqualNP.ResolutionCover.SliceComparator.SparseOccurrencePair

open PEqualNP.Outside.L_lib_823 (Cb)
open ParityWitnessGraph (CNF Holds)
open OccurrenceCnf (uses linked linkedClone projected_linkedClone)
open IntervalSeparator (Separates Positive Negative)

variable {n s : ℕ} {A B : Type}

def support {D W : Type} (F : CNF (D ⊕ W)) (x : D → Bool) : Prop :=
  ∃ w : W → Bool, Holds (Sum.elim x w) F

variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable (F : CNF (Fin n ⊕ A)) (G : CNF (Fin n ⊕ B))

/-- Keep the interval ports public and keep the old data and witnesses private. -/
noncomputable def lowerToUpper := linkedClone F Sum.inl Sum.inr

noncomputable def upperToLower := linkedClone G Sum.inr Sum.inl

theorem lowerToUpper_support (x : IntervalSeparator.Ports (Fin n)) :
    support (lowerToUpper F) x ↔ Positive (support F) x := by
  unfold support lowerToUpper
  rw [projected_linkedClone]
  constructor
  · rintro ⟨z, valid, bounds⟩
    exact ⟨z, fun d => (bounds d).1, fun d => (bounds d).2, valid⟩
  · rintro ⟨z, left, right, valid⟩
    exact ⟨z, valid, fun d => ⟨left d,right d⟩⟩

theorem upperToLower_support (x : IntervalSeparator.Ports (Fin n)) :
    support (upperToLower G) x ↔ Negative (support G) x := by
  unfold support upperToLower
  rw [projected_linkedClone]
  constructor
  · rintro ⟨z, valid, bounds⟩
    exact ⟨z, fun d => (bounds d).1, fun d => (bounds d).2, valid⟩
  · rintro ⟨z, left, right, valid⟩
    exact ⟨z, valid, fun d => ⟨left d,right d⟩⟩

theorem shared_occurrences (i : Fin n ⊕ Fin n) :
    uses (lowerToUpper F) (.inl i) + uses (upperToLower G) (.inl i) ≤ 2 := by
  have low := OccurrenceCnf.linkedClone_visible_le_one F Sum.inl_injective Sum.inr_injective
    (fun _ _ => Sum.inl_ne_inr) i
  have high := OccurrenceCnf.linkedClone_visible_le_one G Sum.inr_injective Sum.inl_injective
    (fun _ _ => Sum.inr_ne_inl) i
  exact Nat.add_le_add low high

theorem disjoint_iff :
    (∀ x, support (lowerToUpper F) x → ¬ support (upperToLower G) x) ↔
      ∀ x, support F x → ¬ support G x := by
  simp only [lowerToUpper_support, upperToLower_support, IntervalSeparator.disjoint_iff]

/-- This sparsification loses at most a factor of two in the ordinary budget. -/
theorem separator_budgets (budget : 1 ≤ s) :
    ((∃ c, Separates (support (lowerToUpper F)) (support (upperToLower G)) c ∧
        Cb (Fin n ⊕ Fin n) s c) → ∃ c, Separates (support F) (support G) c ∧ Cb (Fin n) s c) ∧
    ((∃ c, Separates (support F) (support G) c ∧ Cb (Fin n) s c) →
      ∃ c, Separates (support (lowerToUpper F)) (support (upperToLower G)) c ∧
        Cb (Fin n ⊕ Fin n) (2*s) c) := by
  simp only [Separates, lowerToUpper_support, upperToLower_support]
  constructor
  · rintro ⟨c, valid, compiled⟩
    exact ⟨_, IntervalSeparator.restrict_separator valid, IntervalSeparator.cb_restrict compiled⟩
  · rintro ⟨c, valid, compiled⟩
    exact IntervalSeparator.lift_compiled_separator_budget budget valid compiled

end PEqualNP.ResolutionCover.SliceComparator.SparseOccurrencePair
