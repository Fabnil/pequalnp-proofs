import Mathlib

open scoped BigOperators

namespace PEqualNP.Research.CountPatternProtocol

private def localTerm {κ : Type*} [Fintype κ] [LinearOrder κ]
    (x : κ → ℤ) (j : κ) : ℤ :=
  (∏ i ∈ Finset.univ.filter (· < j), (1 - x i)) *
    ∏ i ∈ Finset.univ.filter (j < ·), -x i

private theorem sum_localTerm {κ : Type*} [Fintype κ] [LinearOrder κ] (x : κ → ℤ) :
    (∑ j, localTerm x j) = (∏ j, (1 - x j)) - (∏ j, -x j) := by
  have h := Finset.prod_add_ordered (Finset.univ : Finset κ)
    (fun j => -x j) (fun _ => (1 : ℤ))
  simp only [neg_add_eq_sub, one_mul] at h
  change (∏ j, (1 - x j)) = (∏ j, -x j) + ∑ j, localTerm x j at h
  omega

/-- The difference of a product of complementary bits and a product of
negative bits is an exact sum of missing-column contributions. -/
theorem adjusted_product_count_has_local_views {ι κ : Type*}
    [Fintype ι] [Fintype κ] [LinearOrder κ] :
    ∃ score : κ → (ι → κ → ℤ) → ℤ,
      (∀ j (X Y : ι → κ → ℤ),
        (∀ i l, l ≠ j → X i l = Y i l) → score j X = score j Y) ∧
      (∀ X : ι → κ → ℤ, (∑ j, score j X) = ∑ i,
        ((∏ j, (1 - X i j)) - (∏ j, -X i j))) := by
  refine ⟨fun j X => ∑ i, localTerm (X i) j, ?_, ?_⟩
  · intro j X Y hview
    apply Finset.sum_congr rfl
    intro i _
    unfold localTerm
    congr 1
    · apply Finset.prod_congr rfl
      intro l hl
      rw [hview i l (ne_of_lt (Finset.mem_filter.mp hl).2)]
    · apply Finset.prod_congr rfl
      intro l hl
      rw [hview i l (ne_of_gt (Finset.mem_filter.mp hl).2)]
  · intro X
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun i _ => sum_localTerm (X i))

/-- A fixed signed combination of three threshold indicators recognizes an
integer equality, for either value of the extra bit. -/
theorem three_thresholds_count_zero (n : ℤ) (b : Bool) :
    let x : ℤ := if b then 1 else 0
    2 * (if 0 < 1 - n then 1 else 0) -
          (if 0 < x - n then 1 else 0) -
          (if 0 < 1 - x - n then 1 else 0) = if n = 0 then (1 : ℤ) else 0 := by
  cases b <;> simp <;> split_ifs <;> omega

end PEqualNP.Research.CountPatternProtocol

#print axioms PEqualNP.Research.CountPatternProtocol.adjusted_product_count_has_local_views
#print axioms PEqualNP.Research.CountPatternProtocol.three_thresholds_count_zero
