import Mathlib

namespace PEqualNP.Research.SpectatorRankObstruction

open Finset
open scoped BigOperators

def rank (half : Nat) (f : Nat → Nat) : Nat := ((range (2 * half)).image f).card

theorem high_rank_endpoints (half : Nat) (f : Nat → Nat) (hf : Monotone f)
    (hbound : ∀ x < 2 * half, f x < 2 * half) (hr : half < rank half f) :
    f 0 < half ∧ half ≤ f (2 * half - 1) := by
  constructor
  · by_contra! hlo
    have hs : (range (2 * half)).image f ⊆ Ico half (2 * half) := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      exact mem_Ico.mpr ⟨hlo.trans (hf (by omega)), hbound x (mem_range.mp hx)⟩
    have hcard := card_le_card hs
    unfold rank at hr
    simp [Nat.card_Ico] at hcard
    omega
  · by_contra! hhi
    have hs : (range (2 * half)).image f ⊆ range half := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      have hx' := mem_range.mp hx
      exact mem_range.mpr ((hf (show x ≤ 2 * half - 1 by omega)).trans_lt hhi)
    have hcard := card_le_card hs
    unfold rank at hr
    simp at hcard
    omega

def endpointTopSpan (half : Nat) (f : Nat → Nat) : ZMod 2 :=
  (if f 0 < half then 0 else 1) + (if f (2 * half - 1) < half then 0 else 1)

/-- The nonzero cubic coefficient on the endpoint span excludes a full
three-dimensional clock cube of letters all above half rank. -/
theorem clock_cube_has_half_rank (half : Nat) (f : Fin 8 → Nat → Nat)
    (hmono : ∀ t, Monotone (f t)) (hbound : ∀ t x, x < 2 * half → f t x < 2 * half)
    (hcube : (∑ t, endpointTopSpan half (f t)) = 1) :
    ∃ t, rank half (f t) ≤ half := by
  by_contra! hall
  have hspan (t : Fin 8) : endpointTopSpan half (f t) = 1 := by
    obtain ⟨hlo, hhi⟩ := high_rank_endpoints half (f t) (hmono t) (hbound t) (hall t)
    simp [endpointTopSpan, hlo, not_lt_of_ge hhi]
  have hz : (∑ t, endpointTopSpan half (f t)) = 0 := by
    simp_rw [hspan]
    decide
  exact (by decide : (0 : ZMod 2) ≠ 1) (hz.symm.trans hcube)

#print axioms high_rank_endpoints
#print axioms clock_cube_has_half_rank

end PEqualNP.Research.SpectatorRankObstruction
