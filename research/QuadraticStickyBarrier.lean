import Std

namespace QuadraticStickyBarrier

def lowParity (a b c d : Nat) : Nat :=
  (a % 2 + b % 2 + c % 2 + d % 2) % 2

def highParity (a b c d : Nat) : Nat :=
  lowParity (a / 2) (b / 2) (c / 2) (d / 2)

theorem oddForcesIncrease {a b c d : Nat}
    (h₁ : a ≤ b) (h₂ : b ≤ c) (h₃ : c ≤ d)
    (odd : lowParity a b c d = 1) : a < d := by
  unfold lowParity at odd
  by_cases increases : a < d
  · exact increases
  · have h₄ : b = a := by omega
    have h₅ : c = a := by omega
    have h₆ : d = a := by omega
    rw [h₄, h₅, h₆] at odd
    omega

/-- A monotone two-bit output has only three units of increase across all three
    consecutive blocks. Odd lower-bit parity in every block makes the
    middle block have a different upper-bit parity from the first. -/
theorem threeBlockParity
    {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃ : Nat}
    (ha₁ : a₀ ≤ a₁) (ha₂ : a₁ ≤ a₂) (ha₃ : a₂ ≤ a₃) (hab : a₃ ≤ b₀)
    (hb₁ : b₀ ≤ b₁) (hb₂ : b₁ ≤ b₂) (hb₃ : b₂ ≤ b₃) (hbc : b₃ ≤ c₀)
    (hc₁ : c₀ ≤ c₁) (hc₂ : c₁ ≤ c₂) (hc₃ : c₂ ≤ c₃) (bound : c₃ < 4)
    (oddA : lowParity a₀ a₁ a₂ a₃ = 1)
    (oddB : lowParity b₀ b₁ b₂ b₃ = 1)
    (oddC : lowParity c₀ c₁ c₂ c₃ = 1) :
    highParity a₀ a₁ a₂ a₃ = 0 ∧ highParity b₀ b₁ b₂ b₃ = 1 := by
  have hA := oddForcesIncrease ha₁ ha₂ ha₃ oddA
  have hB := oddForcesIncrease hb₁ hb₂ hb₃ oddB
  have hC := oddForcesIncrease hc₁ hc₂ hc₃ oddC
  have enda : a₃ = 1 := by omega
  have startb : b₀ = 1 := by omega
  have endb : b₃ = 2 := by omega
  constructor
  · unfold highParity lowParity
    omega
  · unfold highParity lowParity at *
    omega

end QuadraticStickyBarrier

#print axioms QuadraticStickyBarrier.oddForcesIncrease
#print axioms QuadraticStickyBarrier.threeBlockParity
