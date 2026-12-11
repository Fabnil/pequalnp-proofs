import Mathlib

namespace PEqualNP.Research.ModularPhaseProbes

theorem close_pairs_card_le {A B I K : Type*} [Fintype A] [Fintype I]
    [DecidableEq K] (left : A → I → K) (right : B → I → K) (radius : ℕ)
    (candidates : Finset B)
    (hsep : ∀ a a', a ≠ a' → 2 * radius < hammingDist (left a) (left a')) :
    ((Finset.univ.product candidates).filter
      (fun pair : A × B => hammingDist (left pair.1) (right pair.2) ≤ radius)).card ≤
      candidates.card := by
  apply Finset.card_le_card_of_injOn Prod.snd
  · intro pair h
    exact (Finset.mem_product.mp (Finset.mem_filter.mp h).1).2
  · intro pair hPair other hOther hSame
    have hFirst := (Finset.mem_filter.mp hPair).2
    have hSecond := (Finset.mem_filter.mp hOther).2
    apply Prod.ext _ hSame
    by_contra hNe
    have hDistance := hammingDist_triangle_right (left pair.1) (left other.1) (right pair.2)
    rw [hSame] at hDistance
    rw [hSame] at hFirst
    have hSeparation := hsep pair.1 other.1 hNe
    omega

def modSevenResidues : Finset (ZMod 7) := {3, 5, 6}

theorem mod_seven_unique_difference : ∀ d : ZMod 7, d ≠ 0 →
    ((Finset.univ : Finset (ZMod 7 × ZMod 7)).filter
      (fun uv => uv.1 ∈ modSevenResidues ∧ uv.2 ∈ modSevenResidues ∧ uv.1 - uv.2 = d)).card = 1 :=
  by decide

theorem six_phase_squared_margin : (1 / 6 : ℚ) < (293 : ℚ)^2 / (175^2 * 15) := by
  norm_num

#print axioms close_pairs_card_le
#print axioms mod_seven_unique_difference
#print axioms six_phase_squared_margin

end PEqualNP.Research.ModularPhaseProbes
