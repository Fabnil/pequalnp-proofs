import Mathlib

open scoped BigOperators

namespace MaskedWalshGram

variable {R V W : Type*} [CommRing R] [Fintype V] [Fintype W]

/-- An edge mask keeps or removes whole character blocks of the permuted Walsh matrix. -/
def entry (χ : V → V → R) (H : W → W → R) (keep : V → V → Bool)
    (i a : V) (c : W) (j b : V) (d : W) : R :=
  if keep i j then χ j a * χ i b * H c d else 0

/-- For each row group, the masked column Gram term vanishes across distinct
column groups or distinct internal Walsh frequencies. -/
theorem block_pair_gram [DecidableEq V] [DecidableEq W]
    (χ : V → V → R) (H : W → W → R) (keep : V → V → Bool)
    (hχ : ∀ j j', ∑ a, χ j a * χ j' a = if j = j' then (Fintype.card V : R) else 0)
    (hH : ∀ d d', ∑ c, H c d * H c d' = if d = d' then (Fintype.card W : R) else 0)
    (i j j' b b' : V) (d d' : W) :
    (∑ a, ∑ c, entry χ H keep i a c j b d * entry χ H keep i a c j' b' d') =
      if j = j' ∧ d = d' ∧ keep i j = true
      then (Fintype.card V : R) * (Fintype.card W : R) * (χ i b * χ i b') else 0 := by
  by_cases hj : keep i j = true
  · by_cases hj' : keep i j' = true
    · have hfactor (a : V) (c : W) :
          entry χ H keep i a c j b d * entry χ H keep i a c j' b' d' =
            ((χ j a * χ j' a) * (χ i b * χ i b')) * (H c d * H c d') := by
        simp only [entry, hj, hj', ite_true]
        ring
      simp_rw [hfactor, ← Finset.mul_sum]
      rw [← Finset.sum_mul, ← Finset.sum_mul, hχ, hH]
      by_cases h_j : j = j' <;> by_cases h_d : d = d' <;>
        simp [hj, hj', h_j, h_d, mul_assoc, mul_comm]
    · have hne : j ≠ j' := fun h => hj' (h ▸ hj)
      simp [entry, hj, hj', hne]
  · simp [entry, hj]

/-- Distinct column groups are orthogonal after any mask of whole blocks. -/
theorem distinct_column_groups_orthogonal [DecidableEq V] [DecidableEq W]
    (χ : V → V → R) (H : W → W → R) (keep : V → V → Bool)
    (hχ : ∀ j j', ∑ a, χ j a * χ j' a = if j = j' then (Fintype.card V : R) else 0)
    (hH : ∀ d d', ∑ c, H c d * H c d' = if d = d' then (Fintype.card W : R) else 0)
    (j j' b b' : V) (d d' : W) (hne : j ≠ j') :
    (∑ i, ∑ a, ∑ c, entry χ H keep i a c j b d * entry χ H keep i a c j' b' d') = 0 := by
  simp [block_pair_gram χ H keep hχ hH, hne]

end MaskedWalshGram

#print axioms MaskedWalshGram.block_pair_gram
#print axioms MaskedWalshGram.distinct_column_groups_orthogonal
