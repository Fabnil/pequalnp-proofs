import Mathlib

namespace PEqualNP.Research.AmbiguousResetThree

/-- Eight one-read letters on four ordered states. -/
def letter (b₀ b₁ b₂ : Bool) : Fin 8 → Fin 4 → Fin 4
  | 0 => if b₀ then ![2, 3, 3, 3] else id
  | 1 => if b₁ then ![1, 2, 2, 3] else id
  | 2 => if b₀ then ![1, 1, 1, 2] else id
  | 3 => if b₂ then ![1, 2, 3, 3] else id
  | 4 => if b₂ then ![0, 0, 1, 2] else id
  | 5 => if b₀ then ![2, 2, 3, 3] else id
  | 6 => if b₁ then ![0, 0, 1, 2] else ![0, 1, 1, 2]
  | 7 => if b₀ then ![0, 0, 1, 2] else id

def trajectory (b₀ b₁ b₂ : Bool) : ℕ → Fin 4 → Fin 4
  | 0, x => x
  | t + 1, x =>
    if h : t < 8 then letter b₀ b₁ b₂ ⟨t, h⟩ (trajectory b₀ b₁ b₂ t x)
    else trajectory b₀ b₁ b₂ t x

theorem letter_ordered_nonexpansive (b₀ b₁ b₂ : Bool) (i : Fin 8) :
    ∀ x y : Fin 4, x ≤ y →
      letter b₀ b₁ b₂ i x ≤ letter b₀ b₁ b₂ i y ∧
      (letter b₀ b₁ b₂ i y).val + x.val ≤ (letter b₀ b₁ b₂ i x).val + y.val := by
  fin_cases i <;> cases b₀ <;> cases b₁ <;> cases b₂ <;> decide

theorem two_anchors_reset (b₀ b₁ b₂ : Bool) :
    trajectory b₀ b₁ b₂ 8 0 = 0 ∧ trajectory b₀ b₁ b₂ 8 1 = 1 := by
  cases b₀ <;> cases b₁ <;> cases b₂ <;> decide

theorem rank_at_least_two (b₀ b₁ b₂ : Bool) :
    2 ≤ (Finset.univ.image (trajectory b₀ b₁ b₂ 8)).card := by
  cases b₀ <;> cases b₁ <;> cases b₂ <;> decide

/-- A threshold on the lower anchor's displacement detects any one of three flags. -/
theorem threshold_reads_or (b₀ b₁ b₂ : Bool) :
    (0 : Fin 4) < trajectory b₀ b₁ b₂ 4 0 ↔ (b₀ || b₁ || b₂) = true := by
  cases b₀ <;> cases b₁ <;> cases b₂ <;> decide

end PEqualNP.Research.AmbiguousResetThree

#print axioms PEqualNP.Research.AmbiguousResetThree.letter_ordered_nonexpansive
#print axioms PEqualNP.Research.AmbiguousResetThree.two_anchors_reset
#print axioms PEqualNP.Research.AmbiguousResetThree.rank_at_least_two
#print axioms PEqualNP.Research.AmbiguousResetThree.threshold_reads_or
