import Mathlib.Algebra.Order.Ring.Int

namespace PEqualNP.ResolutionCover.OrderedAlternationGap

/-- Every nonzero step has the expected sign, which flips after that step. -/
def Alternates (next : Int) : List Int → Prop
  | [] => True
  | step :: tail =>
      if step = 0 then Alternates next tail
      else step = next ∧ Alternates (-next) tail

/-- Sum the quadratic penalties of all nonempty prefix heights. -/
def penalty (height : Int) : List Int → Int
  | [] => 0
  | step :: tail =>
      let after := height + step
      after * (after - 1) + penalty after tail

private theorem digit_nonneg (height : Int) : 0 ≤ height * (height - 1) := by
  by_cases low : height ≤ 0
  · exact mul_nonneg_of_nonpos_of_nonpos low (by omega)
  · exact mul_nonneg (by omega) (by omega)

private theorem digit_zero (height : Int) : height * (height - 1) = 0 ↔
    height = 0 ∨ height = 1 := by
  rw [mul_eq_zero]
  omega

theorem penalty_nonnegative (height : Int) (word : List Int) :
    0 ≤ penalty height word := by
  induction word generalizing height with
  | nil => simp [penalty]
  | cons step tail ih =>
    exact add_nonneg (digit_nonneg _) (ih (height + step))

private theorem penalty_cons_zero (height step : Int) (tail : List Int) :
    penalty height (step :: tail) = 0 ↔
      (height + step = 0 ∨ height + step = 1) ∧ penalty (height + step) tail = 0 := by
  rw [penalty, ← digit_zero]
  have digit := digit_nonneg (height + step)
  have rest := penalty_nonnegative (height + step) tail
  omega

/-- An identity-erased word alternates from the chosen height exactly when
all signed prefix counts remain in the two allowed heights. -/
theorem penalty_zero_iff (word : List Int) (height : Int) (inside : height = 0 ∨ height = 1) :
    penalty height word = 0 ↔ Alternates (1 - 2 * height) word := by
  induction word generalizing height with
  | nil => simp [penalty, Alternates]
  | cons step tail ih =>
    by_cases idle : step = 0
    · subst step
      simpa [penalty_cons_zero, Alternates, inside] using ih height inside
    · rw [penalty_cons_zero, Alternates, ite_eq_right idle]
      constructor
      · rintro ⟨nextInside, zeroTail⟩
        have signEq : step = 1 - 2 * height := by omega
        have switches : 1 - 2 * (height + step) = -(1 - 2 * height) := by omega
        exact ⟨signEq, switches ▸ ((ih (height + step) nextInside).mp zeroTail)⟩
      · rintro ⟨signEq, rest⟩
        have nextInside : height + step = 0 ∨ height + step = 1 := by omega
        have switches : 1 - 2 * (height + step) = -(1 - 2 * height) := by omega
        rw [← switches] at rest
        exact ⟨nextInside, (ih (height + step) nextInside).mpr rest⟩

theorem initial_penalty_zero_iff (word : List Int) :
    penalty 0 word = 0 ↔ Alternates 1 word := by
  simpa using penalty_zero_iff word 0 (Or.inl rfl)

end PEqualNP.ResolutionCover.OrderedAlternationGap
