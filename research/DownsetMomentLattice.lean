import Mathlib

open scoped BigOperators

namespace DownsetMomentLattice

variable {α : Type*} [DecidableEq α]

def moment (R T : Finset α) : ℤ := if R ⊆ T then 1 else 0

private theorem interval_sum (R S : Finset α) :
    (∑ T ∈ S.powerset, if R ⊆ T then (-1 : ℤ) ^ (S \ T).card else 0) =
      if R = S then 1 else 0 := by
  classical
  by_cases hRS : R ⊆ S
  · rw [← Finset.sum_filter]
    have hreindex :
        S.powerset.filter (R ⊆ ·) = (S \ R).powerset.image (· ∪ R) := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
      constructor
      · rintro ⟨hTS, hRT⟩
        refine ⟨T \ R, ?_, Finset.sdiff_union_of_subset hRT⟩
        intro i hi
        simp only [Finset.mem_sdiff] at hi ⊢
        exact ⟨hTS hi.1, hi.2⟩
      · rintro ⟨U, hU, rfl⟩
        exact ⟨Finset.union_subset (hU.trans Finset.sdiff_subset) hRS,
          Finset.subset_union_right⟩
    rw [hreindex, Finset.sum_image]
    · have hexp : ∀ U : Finset α, S \ (U ∪ R) = (S \ R) \ U := by
        intro U
        ext i
        simp only [Finset.mem_sdiff, Finset.mem_union]
        tauto
      simp_rw [hexp]
      have hrexp :
          (∑ U ∈ (S \ R).powerset, (-1 : ℤ) ^ ((S \ R) \ U).card) =
            ∑ U ∈ (S \ R).powerset, (-1 : ℤ) ^ ((S \ R).card - U.card) := by
        apply Finset.sum_congr rfl
        intro U hU
        rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hU)]
      have hpow := Finset.sum_pow_mul_eq_add_pow (1 : ℤ) (-1) (S \ R)
      simp only [one_pow, one_mul, add_neg_cancel] at hpow
      rw [hrexp, hpow]
      by_cases h : R = S
      · subst R
        simp
      · rw [ite_eq_right h, zero_pow]
        intro hzero
        exact h (Finset.Subset.antisymm hRS (Finset.sdiff_eq_empty_iff_subset.mp
          (Finset.card_eq_zero.mp hzero)))
    · intro U hU V hV heq
      have hdisj (W : Finset α) (hW : W ∈ (S \ R).powerset) : Disjoint W R :=
        Finset.disjoint_left.mpr fun i hi hR =>
          (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hW hi)).2 hR
      have heq' := congrArg (· \ R) heq
      rwa [Finset.union_sdiff_cancel_right (hdisj U hU),
        Finset.union_sdiff_cancel_right (hdisj V hV)] at heq'
  · have hne : R ≠ S := fun h => hRS (h ▸ Finset.Subset.refl _)
    rw [ite_eq_right hne]
    apply Finset.sum_eq_zero
    intro T hT
    exact ite_eq_right (fun hRT => hRS (hRT.trans (Finset.mem_powerset.mp hT)))

/-- Downset monomial columns at the downset's own anchors generate the
entire integer moment lattice with the given inclusion-exclusion coefficients. -/
theorem integer_expansion (D : Finset (Finset α))
    (hdown : ∀ ⦃S T : Finset α⦄, S ∈ D → T ⊆ S → T ∈ D)
    (delta : Finset α → ℤ) (R : Finset α) (hR : R ∈ D) :
    (∑ T ∈ D, (∑ S ∈ D, if T ⊆ S then (-1 : ℤ) ^ (S \ T).card * delta S else 0)
       * moment R T) = delta R := by
  classical
  simp_rw [Finset.sum_mul, mul_comm _ (moment R _)]
  rw [Finset.sum_comm]
  calc
    _ = ∑ S ∈ D, (∑ T ∈ D.filter (· ⊆ S),
          if R ⊆ T then (-1 : ℤ) ^ (S \ T).card else 0) * delta S := by
      apply Finset.sum_congr rfl
      intro S hS
      rw [Finset.sum_filter, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro T hT
      unfold moment
      split_ifs <;> simp
    _ = ∑ S ∈ D, (if R = S then 1 else 0) * delta S := by
      apply Finset.sum_congr rfl
      intro S hS
      have hS' : D.filter (· ⊆ S) = S.powerset := by
        ext T
        simp only [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨And.right, fun h => ⟨hdown hS h, h⟩⟩
      rw [hS', interval_sum]
    _ = delta R := by
      rw [Finset.sum_eq_single_of_mem R hR]
      · simp
      · intro S _ hne
        simp [Ne.symm hne]


/-- A signed combination of anchor columns at the subsets of S
isolates the S-block of the cylinder moment vector. -/
theorem cylinder_layer_isolation (R S : Finset α) (a : ℤ) :
    (∑ T ∈ S.powerset, (-1 : ℤ) ^ (S \ T).card * (moment R T * a)) =
      if R = S then a else 0 := by
  calc
    _ = (∑ T ∈ S.powerset, if R ⊆ T then (-1 : ℤ) ^ (S \ T).card else 0) * a := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro T _
      by_cases h : R ⊆ T <;> simp [moment, h]
    _ = _ := by
      rw [interval_sum]
      split <;> simp

end DownsetMomentLattice
