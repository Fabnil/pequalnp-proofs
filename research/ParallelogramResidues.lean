import Mathlib

namespace ParallelogramResidues

def label (w : ZMod 7) : Bool :=
  decide (w = 0 ∨ w = 1 ∨ w = 3)

set_option maxHeartbeats 10000000 in
theorem every_pair_of_labels :
    ∀ δ : ZMod 7, δ ≠ 0 → ∀ a b : Bool,
      ∃ u : ZMod 7, label u = a ∧ label (u + δ) = b := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem every_label_pattern_at_total :
    ∀ τ : ZMod 7, ∀ a b c d : Bool,
      ∃ u v w : ZMod 7,
        label u = a ∧ label v = b ∧ label w = c ∧ label (τ - u - v - w) = d := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem every_label_pattern_at_mixed_total :
    ∀ τ : ZMod 7, ∀ a b c d : Bool,
      ∃ u v w : ZMod 7,
        label u = a ∧ label v = b ∧ label w = c ∧ label (τ - u + v + w) = d := by
  decide +kernel

theorem fourth_zero_of_relation {K : Type*} [Field K]
    (a b c d u v w z : K) (hd : d ≠ 0)
    (h : a * u + b * v + c * w + d * z = 0)
    (hu : u = 0) (hv : v = 0) (hw : w = 0) : z = 0 := by
  have hdz : d * z = 0 := by simpa [hu, hv, hw] using h
  exact (mul_eq_zero.mp hdz).resolve_left hd

end ParallelogramResidues

#print axioms ParallelogramResidues.every_pair_of_labels
#print axioms ParallelogramResidues.every_label_pattern_at_total
#print axioms ParallelogramResidues.every_label_pattern_at_mixed_total
#print axioms ParallelogramResidues.fourth_zero_of_relation
