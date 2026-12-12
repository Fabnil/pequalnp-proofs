import Mathlib

namespace PEqualNP.Research.RankThreeClockFactors

def upLower (x : Fin 4) : Fin 4 := if x = 0 then 1 else x
def upMiddle (x : Fin 4) : Fin 4 := if x = 1 then 2 else x
def upUpper (x : Fin 4) : Fin 4 := if x = 2 then 3 else x
def downMiddle (x : Fin 4) : Fin 4 := if x = 2 then 1 else x
def downLower (x : Fin 4) : Fin 4 := if x = 1 then 0 else x

def goodFactor (f : Fin 4 → Fin 4) : Prop :=
  (∀ x y, x ≤ y → f x ≤ f y) ∧
  (∀ x, f (f x) = f x) ∧
  (Finset.univ.image f).card = 3

theorem factors_exact_rank_three :
    goodFactor upLower ∧ goodFactor upMiddle ∧ goodFactor upUpper ∧
    goodFactor downMiddle ∧ goodFactor downLower := by
  unfold goodFactor
  decide +kernel

theorem reset_and_latch_factor :
    (∀ x, upMiddle (upLower x) = if x = 3 then 3 else 2) ∧
    (∀ x, upUpper (upMiddle x) = if x = 0 then 0 else 3) := by
  decide +kernel

#print axioms factors_exact_rank_three
#print axioms reset_and_latch_factor

end PEqualNP.Research.RankThreeClockFactors
