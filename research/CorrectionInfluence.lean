import Mathlib

namespace PEqualNP.Research.CorrectionInfluence

open scoped BigOperators

/-- Record a changed edge at one of its two endpoints. The directed count
    counts each bit flip at both endpoints, giving the factor of two. -/
theorem change_count_le_twice_record_count
    {Input Coordinate Value : Type*} [Fintype Input] [Fintype Coordinate]
    [DecidableEq Coordinate] [DecidableEq Value]
    (flip : Coordinate → Input → Input)
    (involutive : ∀ i, Function.Involutive (flip i))
    (value : Input → Value) (record : Input → Finset Coordinate)
    (covers : ∀ x i, value x ≠ value (flip i x) →
      i ∈ record x ∨ i ∈ record (flip i x)) :
    (∑ x, (Finset.univ.filter fun i => value x ≠ value (flip i x)).card) ≤
      2 * ∑ x, (record x).card := by
  let hit (x : Input) (i : Coordinate) : ℕ := if i ∈ record x then 1 else 0
  have count (x : Input) : (∑ i, hit x i) = (record x).card := by
    simp [hit]
  have reindex (i : Coordinate) :
      (∑ x, hit (flip i x) i) = ∑ x, hit x i :=
    Equiv.sum_comp ((involutive i).toPerm) (fun x => hit x i)
  calc
    _ = ∑ x, ∑ i, (if value x ≠ value (flip i x) then 1 else 0 : ℕ) := by
      simp only [Finset.sum_boole, Nat.cast_id]
    _ ≤ ∑ x, ∑ i, (hit x i + hit (flip i x) i) := by
      apply Finset.sum_le_sum
      intro x _
      apply Finset.sum_le_sum
      intro i _
      by_cases changed : value x = value (flip i x)
      · simp [changed]
      · rcases covers x i changed with here | there
        · simp [changed, hit, here]
        · simp [changed, hit, there]
    _ = (∑ x, ∑ i, hit x i) + (∑ i, ∑ x, hit (flip i x) i) := by
      simp only [Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_comm
    _ = 2 * ∑ x, (record x).card := by
      simp only [reindex, Finset.sum_comm (f := fun i x => hit x i), count, two_mul]

/-- At the first divergent correction, one update was nonzero. Agreement
    on the witness endpoint's recorded coordinate would reproduce that
    update at the other endpoint and preclude divergence. -/
theorem final_change_covered_by_first_divergence
    {Input Coordinate Value : Type*} [DecidableEq Coordinate]
    (steps : ℕ) (flip : Coordinate → Input → Input)
    (involutive : ∀ i, Function.Involutive (flip i))
    (value : ℕ → Input → Value) (record : Input → Finset Coordinate)
    (initial : ∀ x y, value 0 x = value 0 y)
    (agrees : ∀ x i t, t < steps → value t x = value t (flip i x) →
      value (t + 1) x ≠ value t x → i ∉ record x →
      value (t + 1) x = value (t + 1) (flip i x)) :
    ∀ x i, value steps x ≠ value steps (flip i x) →
      i ∈ record x ∨ i ∈ record (flip i x) := by
  intro x i changed
  by_contra uncovered
  push Not at uncovered
  apply changed
  have same : ∀ t ≤ steps, value t x = value t (flip i x) := by
    intro t
    induction t with
    | zero => exact fun _ => initial _ _
    | succ t ih =>
      intro upper
      have ht : t < steps := upper
      have eqPrev := ih (Nat.le_of_lt ht)
      by_cases left : value (t + 1) x = value t x
      · by_cases right : value (t + 1) (flip i x) = value t (flip i x)
        · exact left.trans (eqPrev.trans right.symm)
        · have mirror : value t (flip i x) = value t (flip i (flip i x)) := by
            rw [involutive i x]
            exact eqPrev.symm
          have right' : value (t + 1) (flip i x) = value (t + 1) (flip i (flip i x)) :=
            agrees (flip i x) i t ht mirror right uncovered.2
          rw [involutive i x] at right'
          exact right'.symm
      · exact agrees x i t ht eqPrev left uncovered.1
  exact same steps le_rfl

end PEqualNP.Research.CorrectionInfluence

#print axioms PEqualNP.Research.CorrectionInfluence.change_count_le_twice_record_count
#print axioms PEqualNP.Research.CorrectionInfluence.final_change_covered_by_first_divergence
