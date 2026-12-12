import Mathlib

namespace PEqualNP.Research.AffineDeletionCounting

open scoped BigOperators

variable {Variant Point Component : Type*}
variable [DecidableEq Variant] [DecidableEq Point]

omit [DecidableEq Variant] in
/-- If each point is lost in at most `d` variants, and each nonempty loss
has at least a `1/a` fraction of the baseline points, at most `a*d`
variants lose any point. -/
theorem card_nonempty_losses_le (variants : Finset Variant) (baseline : Finset Point)
    (loss : Variant → Finset Point) (a d : ℕ) (nonempty : baseline.Nonempty)
    (inside : ∀ v ∈ variants, loss v ⊆ baseline)
    (large : ∀ v ∈ variants, (loss v).Nonempty → baseline.card ≤ a * (loss v).card)
    (bounded : ∀ x ∈ baseline, (variants.filter fun v => x ∈ loss v).card ≤ d) :
    (variants.filter fun v => (loss v).Nonempty).card ≤ a * d := by
  let active := variants.filter fun v => (loss v).Nonempty
  have lower : active.card * baseline.card ≤ a * ∑ v ∈ active, (loss v).card := by
    calc
      _ = ∑ _v ∈ active, baseline.card := by simp
      _ ≤ ∑ v ∈ active, a * (loss v).card := by
        apply Finset.sum_le_sum
        intro v hv
        exact large v (Finset.mem_filter.mp hv).1 (Finset.mem_filter.mp hv).2
      _ = _ := (Finset.mul_sum _ _ _).symm
  have row (v : Variant) (hv : v ∈ variants) :
      (loss v).card = ∑ x ∈ baseline, if x ∈ loss v then 1 else 0 := by
    rw [Finset.sum_boole]
    congr 1
    ext x
    exact ⟨fun hx => Finset.mem_filter.mpr ⟨inside v hv hx, hx⟩,
      fun hx => (Finset.mem_filter.mp hx).2⟩
  have upper : (∑ v ∈ active, (loss v).card) ≤ baseline.card * d := by
    calc
      _ ≤ ∑ v ∈ variants, (loss v).card :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros; positivity)
      _ = ∑ v ∈ variants, ∑ x ∈ baseline, if x ∈ loss v then 1 else 0 :=
        Finset.sum_congr rfl row
      _ = ∑ x ∈ baseline, ∑ v ∈ variants, if x ∈ loss v then 1 else 0 := Finset.sum_comm
      _ ≤ ∑ _x ∈ baseline, d := by
        apply Finset.sum_le_sum
        intro x hx
        simpa using bounded x hx
      _ = baseline.card * d := by simp
  apply Nat.le_of_mul_le_mul_right _ (Finset.card_pos.mpr nonempty)
  calc
    active.card * baseline.card ≤ a * ∑ v ∈ active, (loss v).card := lower
    _ ≤ a * (baseline.card * d) := Nat.mul_le_mul_left a upper
    _ = (a * d) * baseline.card := by ac_rfl

/-- Counting each nonempty baseline component separately bounds the number
of variants with any loss in a union of baseline components. -/
theorem card_nonempty_losses_cover_le (components : Finset Component)
    (variants : Finset Variant) (baseline : Component → Finset Point)
    (loss : Component → Variant → Finset Point) (a d : ℕ)
    (nonempty : ∀ i ∈ components, (baseline i).Nonempty)
    (inside : ∀ i ∈ components, ∀ v ∈ variants, loss i v ⊆ baseline i)
    (large : ∀ i ∈ components, ∀ v ∈ variants,
        (loss i v).Nonempty → (baseline i).card ≤ a * (loss i v).card)
    (bounded : ∀ i ∈ components, ∀ x ∈ baseline i,
        (variants.filter fun v => x ∈ loss i v).card ≤ d) :
    (components.biUnion fun i => variants.filter fun v => (loss i v).Nonempty).card ≤
      components.card * (a * d) := by
  calc
    _ ≤ ∑ i ∈ components, (variants.filter fun v => (loss i v).Nonempty).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ components, a * d := by
      apply Finset.sum_le_sum
      intro i hi
      exact card_nonempty_losses_le variants (baseline i) (loss i) a d
        (nonempty i hi) (inside i hi) (large i hi) (bounded i hi)
    _ = _ := by simp

end PEqualNP.Research.AffineDeletionCounting

#print axioms PEqualNP.Research.AffineDeletionCounting.card_nonempty_losses_le
#print axioms PEqualNP.Research.AffineDeletionCounting.card_nonempty_losses_cover_le
