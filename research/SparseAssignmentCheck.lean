import ResolutionWidthTripleCover
import PEqualNP.Outside.L_lib_823

namespace PEqualNP.ResolutionCover.SliceComparator.CriticalPair

open PEqualNP.Outside.L_lib_823 (Cb Cmp)
open PEqualNP.SparseTriples (Formula occurrences)
open scoped BigOperators

/-- Conjoin finitely many tests, charging each circuit its own cost. -/
theorem cb_bigAnd_budget {ι I : Type} [Fintype I] (cost : I → ℕ)
    (f : I → (ι → Bool) → Bool) (compiled : ∀ i, Cb ι (cost i) (f i)) :
    Cb ι ((∑ i,cost i)+Fintype.card I+1) (fun x => decide (∀ i,f i x = true)) := by
  have parts := Cmp.pi (κ := Unit) compiled
  have combine := Cb.bigAnd (fun i : I => Cb.var (i,()))
  simp only [Nat.zero_add,Nat.mul_one] at combine
  have joint := Cb.comp parts combine
  apply Cb.congr (joint.mono (by omega))
  intro x
  rfl

variable {v m : ℕ} {len : Fin m → ℕ}

private instance decidesSparseAssignment (U : Finset (Fin v)) (F : Formula v m len)
    (X Y : Fin v → Bool) : Decidable (SparseTriples.Satisfies U F X Y) := by
  unfold SparseTriples.Satisfies
  infer_instance

def sparseAssignmentVerifier (U : Finset (Fin v)) (F : Formula v m len)
    (X Y : Fin v → Bool) : Bool :=
  decide (SparseTriples.Satisfies U F X Y)

@[simp] theorem sparseAssignmentVerifier_iff (U : Finset (Fin v)) (F : Formula v m len)
    (X Y : Fin v → Bool) : sparseAssignmentVerifier U F X Y = true ↔
      SparseTriples.Satisfies U F X Y := by
  simp [sparseAssignmentVerifier]

private def pinFlag (i : Fin v) (w : Fin v ⊕ Fin v → Bool) : Bool :=
  !(xor (w (.inl i)) (w (.inr i)))

private theorem pinFlag_true_iff (i : Fin v) (w : Fin v ⊕ Fin v → Bool) :
    pinFlag i w = true ↔ w (.inr i) = w (.inl i) := by
  cases a : w (.inl i) <;> cases b : w (.inr i) <;> simp [pinFlag,a,b]

private theorem cb_pinFlag (i : Fin v) : Cb (Fin v ⊕ Fin v) 5 (pinFlag i) :=
  ((Cb.var (.inl i : Fin v ⊕ Fin v)).xor (Cb.var (.inr i : Fin v ⊕ Fin v))).not

private def clauseFlag (F : Formula v m len) (h : Fin m) (w : Fin v ⊕ Fin v → Bool) : Bool :=
  decide (∃ j : Fin (len h),w (.inr (F h j).1) = (F h j).2)

private theorem cb_clauseFlag (F : Formula v m len) (h : Fin m) :
    Cb (Fin v ⊕ Fin v) (2*len h+1) (clauseFlag F h) := by
  have literal (j : Fin (len h)) : Cb (Fin v ⊕ Fin v) 1
      (fun w => decide (w (.inr (F h j).1) = (F h j).2)) := by
    have value := Cb.var (.inr (F h j).1 : Fin v ⊕ Fin v)
    cases sign : (F h j).2
    · exact value.not.congr (fun w => by cases w (.inr (F h j).1) <;> rfl)
    · exact (value.mono (by decide)).congr (fun w => by cases w (.inr (F h j).1) <;> rfl)
  have compiled := Cb.bigOr literal
  rw [Fintype.card_fin] at compiled
  apply Cb.congr (compiled.mono (by omega))
  intro w
  apply Bool.eq_iff_iff.mpr
  simp [clauseFlag]

/-- A circuit for the pinned assignment check, with linear cost in the written formula. -/
theorem cb_sparseAssignmentVerifier (U : Finset (Fin v)) (F : Formula v m len) :
    Cb (Fin v ⊕ Fin v) (6*U.card+2*occurrences len+2*m+3)
      (fun w => sparseAssignmentVerifier U F (w ∘ Sum.inl) (w ∘ Sum.inr)) := by
  have pins := Cb.bigAnd (fun i : ↥U => cb_pinFlag i.val)
  rw [Fintype.card_coe] at pins
  have clauses := cb_bigAnd_budget (fun h : Fin m => 2*len h+1) (clauseFlag F) (cb_clauseFlag F)
  have total : (∑ h : Fin m, (2*len h+1)) = 2*occurrences len+m := by
    simp [occurrences,Finset.sum_add_distrib,Finset.mul_sum]
  rw [total,Fintype.card_fin] at clauses
  apply Cb.congr ((pins.and clauses).mono (by omega))
  intro w
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq,pinFlag_true_iff,clauseFlag,
    sparseAssignmentVerifier_iff,SparseTriples.Satisfies,Function.comp_apply]
  constructor
  · rintro ⟨pin,accepted⟩
    exact ⟨fun i hi => pin ⟨i,hi⟩,accepted⟩
  · rintro ⟨pin,accepted⟩
    exact ⟨fun i => pin i.val i.property,accepted⟩

end PEqualNP.ResolutionCover.SliceComparator.CriticalPair
