import Mathlib

/-! Exact counting for the directed-copy-cycle interval cover construction. -/

namespace IntervalCoverCounting

open Function
open Fin.NatCast

/-- The neutral label covers neither occurrence of a variable. -/
def CoversCycle {n : ℕ} (label : Fin (n + 1) → Option Bool) : Prop :=
  ∀ i, label i = some false ∨ label (i + 1) = some true

private theorem iterate_add_one (n k : ℕ) (i : Fin (n + 1)) :
    (fun x : Fin (n + 1) => x + 1)^[k] i = i + (k : Fin (n + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Nat.cast_succ, add_assoc]

private theorem reaches (n : ℕ) (i j : Fin (n + 1)) :
    ∃ k : ℕ, (fun x : Fin (n + 1) => x + 1)^[k] i = j := by
  refine ⟨(j - i).val, ?_⟩
  rw [iterate_add_one, Fin.cast_val_eq_self, add_comm i, sub_add_cancel]

theorem cycle_covered_iff {n : ℕ} {label : Fin (n + 1) → Option Bool} :
    CoversCycle label ↔ ∃ b : Bool, ∀ i, label i = some b := by
  constructor
  · intro covered
    have next_true (i : Fin (n + 1)) (notFalse : label i ≠ some false) :
        label (i + 1) = some true := (covered i).resolve_left notFalse
    have all_true_of_one (i : Fin (n + 1)) (hi : label i = some true) :
        ∀ j, label j = some true := by
      have follows : ∀ k, label ((fun x : Fin (n + 1) => x + 1)^[k] i) = some true := by
        intro k
        induction k with
        | zero => exact hi
        | succ k ih =>
          rw [Function.iterate_succ_apply']
          exact next_true _ (by rw [ih]; decide)
      intro j
      obtain ⟨k, hk⟩ := reaches n i j
      rw [← hk]
      exact follows k
    cases h : label 0 with
    | none =>
      have hsucc := next_true 0 (by simp [h])
      have hzero := all_true_of_one (0 + 1) hsucc 0
      simp [h] at hzero
    | some b =>
      cases b
      · refine ⟨false, fun i => ?_⟩
        by_contra! hne
        have hsucc := next_true i hne
        have hzero := all_true_of_one (i + 1) hsucc 0
        simp [h] at hzero
      · exact ⟨true, all_true_of_one 0 h⟩
  · rintro ⟨b, fixed⟩ i
    cases b
    · exact Or.inl (fixed i)
    · exact Or.inr (fixed (i + 1))

variable {V E : Type*}

/-- Every vertex has a nonempty cycle of copies, including its private copy
when the vertex is isolated. -/
abbrev Copy (copies : V → ℕ) := Σ v, Fin (copies v + 1)

def VertexCover {copies : V → ℕ} (left right : E → Copy copies) (pick : V → Bool) : Prop :=
  ∀ e, pick (left e).1 = true ∨ pick (right e).1 = true

def CoversAll {copies : V → ℕ} (left right : E → Copy copies)
    (label : (v : V) → Fin (copies v + 1) → Option Bool) : Prop :=
  (∀ v, CoversCycle (label v)) ∧
    ∀ e, label (left e).1 (left e).2 = some true ∨ label (right e).1 (right e).2 = some true

private def pickOf {copies : V → ℕ} (label : (v : V) → Fin (copies v + 1) → Option Bool) :
    V → Bool :=
  fun v => (label v 0).getD false

private theorem label_eq_pickOf {copies : V → ℕ} {label : (v : V) → Fin (copies v + 1) → Option Bool}
    (covered : ∀ v, CoversCycle (label v)) (v : V) (i : Fin (copies v + 1)) :
    label v i = some (pickOf label v) := by
  obtain ⟨b, hb⟩ := cycle_covered_iff.mp (covered v)
  simp [pickOf, hb]

/-- Covering partial choices are in bijection with vertex covers. -/
def coverEquiv {copies : V → ℕ} (left right : E → Copy copies) :
    {pick : V → Bool // VertexCover left right pick} ≃
      {label : (v : V) → Fin (copies v + 1) → Option Bool // CoversAll left right label} where
  toFun pick := ⟨fun v _ => some (pick.val v), by
    refine ⟨fun v => cycle_covered_iff.mpr ⟨pick.val v, fun _ => rfl⟩, ?_⟩
    intro e
    simpa using pick.property e⟩
  invFun label := ⟨pickOf label.val, by
    intro e
    have h := label.property.2 e
    rw [label_eq_pickOf label.property.1, label_eq_pickOf label.property.1] at h
    simpa using h⟩
  left_inv pick := rfl
  right_inv label := by
    apply Subtype.ext
    funext v i
    exact (label_eq_pickOf label.property.1 v i).symm

end IntervalCoverCounting

#print axioms IntervalCoverCounting.cycle_covered_iff
#print axioms IntervalCoverCounting.coverEquiv
