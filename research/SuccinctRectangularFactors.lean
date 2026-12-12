import Mathlib

namespace PEqualNP.Research.SuccinctRectangularFactors

def regularSlots (target : ℕ → ℕ) (length : ℕ) : ℕ → List (Option ℕ)
  | 0 => []
  | n+1 => regularSlots target length n ++ [if n < length then some (target n) else none]

def compactSlots (target : ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => compactSlots target n ++ [target n]

theorem exact_padding (target : ℕ → ℕ) (length width : ℕ) :
    (regularSlots target length width).filterMap id = compactSlots target (min width length) := by
  induction width with
  | zero => simp [regularSlots, compactSlots]
  | succ n ih =>
    simp only [regularSlots, List.filterMap_append, ih]
    by_cases h : n < length
    · have h₁ : min n length = n := min_eq_left h.le
      simp [h, h₁, compactSlots]
    · have h₁ : min n length = length := min_eq_right (Nat.le_of_not_gt h)
      have h₂ : min (n+1) length = length := min_eq_right (by omega)
      simp [h, h₁, h₂]

theorem chronological_padding {α : Type} (letter : ℕ → α → α)
    (slots : List (Option ℕ)) (x : α) :
    slots.foldl (fun y slot => slot.elim y (fun j => letter j y)) x =
      (slots.filterMap id).foldl (fun y j => letter j y) x := by
  induction slots generalizing x with
  | nil => rfl
  | cons head rest ih => cases head <;> simp [ih]

theorem rising_length_bound (m i j : ℕ) (hj : j < m) : m+j-i ≤ 2*m := by omega

theorem rising_destination (base m i j : ℕ) (hi : i < m) :
    base+i+(m+j-i) = base+m+j := by omega

/-- The descending lane is the conjugate of the upward identity factorization. -/
theorem falling_target_reflect (m j r : ℕ) (hj : j < m) (hr : r < m) :
    (4*m-1)-(2*m+j-r) = m+(m-1-j)+r := by omega

theorem falling_destination_reflect (m j : ℕ) (hj : j < m) :
    (4*m-1)-(m+j) = 2*m+(m-1-j) := by omega

end PEqualNP.Research.SuccinctRectangularFactors

#print axioms PEqualNP.Research.SuccinctRectangularFactors.exact_padding
#print axioms PEqualNP.Research.SuccinctRectangularFactors.chronological_padding
#print axioms PEqualNP.Research.SuccinctRectangularFactors.rising_length_bound
#print axioms PEqualNP.Research.SuccinctRectangularFactors.rising_destination
#print axioms PEqualNP.Research.SuccinctRectangularFactors.falling_target_reflect
#print axioms PEqualNP.Research.SuccinctRectangularFactors.falling_destination_reflect
