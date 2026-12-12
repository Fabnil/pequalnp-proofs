import Mathlib

namespace PEqualNP.Research.FourStateQuadratic

def applyMask (mask x : Fin 4) : Fin 4 :=
  Fin.ofNat 4 (Nat.xor mask.val x.val)

def increasing (a b c d : Fin 4) : Prop :=
  a ≤ b ∧ b ≤ c ∧ c ≤ d

def countValues (a b c d : Fin 4) : ℕ :=
  ({a, b, c, d} : Finset (Fin 4)).card

theorem rank_three_mask_unique (a b c d mask : Fin 4) :
    increasing a b c d →
    increasing (applyMask mask a) (applyMask mask b) (applyMask mask c) (applyMask mask d) →
    3 ≤ countValues a b c d → mask = 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases mask <;>
    unfold increasing countValues applyMask <;> decide

end PEqualNP.Research.FourStateQuadratic

#print axioms PEqualNP.Research.FourStateQuadratic.rank_three_mask_unique
