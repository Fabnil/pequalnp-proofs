import Mathlib

open scoped BigOperators Classical

namespace PEqualNP.Research.AffineScanWitness

/-- Weighted gluing over additive partial syndromes. -/
theorem weighted_syndrome_join {A B S R : Type*} [Fintype A] [Fintype B] [Fintype S]
    [AddCommGroup S] [Semiring R] (left : A → S) (right : B → S)
    (wl : A → R) (wr : B → R) (target : S) :
    (∑ p : A × B, if left p.1 + right p.2 = target then wl p.1 * wr p.2 else 0) =
      ∑ σ : S, (∑ a : A, if left a = σ then wl a else 0) *
        (∑ b : B, if right b = target - σ then wr b else 0) := by
  classical
  let bucket (σ : S) := ∑ b : B, if right b = target - σ then wr b else 0
  have row (a : A) :
      (∑ b : B, if left a + right b = target then wl a * wr b else 0) =
        wl a * bucket (left a) := by
    unfold bucket
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    have heq : left a + right b = target ↔ right b = target - left a := by
      rw [add_comm (left a), eq_sub_iff_add_eq]
    by_cases h : right b = target - left a
    · rw [ite_eq_left (heq.mpr h), ite_eq_left h]
    · have hn : ¬left a + right b = target := fun he => h (heq.mp he)
      rw [ite_eq_right hn, ite_eq_right h, mul_zero]
  rw [Fintype.sum_prod_type]
  simp_rw [row]
  change (∑ a : A, wl a * bucket (left a)) =
    ∑ σ : S, (∑ a : A, if left a = σ then wl a else 0) * bucket σ
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single (left a)]
  · simp
  · intro σ _ hσ
    simp [Ne.symm hσ]
  · simp

/-- A child syndrome lies in its cut boundary once the parent is compatible
with the outside and its sibling is a valid local sum. -/
theorem child_mem_boundary {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (L R O : Submodule K V) {σ τ : V}
    (hσ : σ ∈ L) (hτ : τ ∈ R) (hout : σ + τ ∈ O) :
    σ ∈ L ⊓ (R ⊔ O) ∧ τ ∈ R ⊓ (L ⊔ O) := by
  have ho₁ : σ + τ ∈ R ⊔ O := Submodule.mem_sup_right hout
  have ho₂ : σ + τ ∈ L ⊔ O := Submodule.mem_sup_right hout
  have ht : τ ∈ R ⊔ O := Submodule.mem_sup_left hτ
  have hs : σ ∈ L ⊔ O := Submodule.mem_sup_left hσ
  refine ⟨⟨hσ, ?_⟩, ⟨hτ, ?_⟩⟩
  · simpa using (R ⊔ O).sub_mem ho₁ ht
  · simpa [add_comm σ τ] using (L ⊔ O).sub_mem ho₂ hs

/-- On an unambiguous relation one can sum over witnesses with no
multiplicity in the projected weights. -/
theorem weighted_unambiguous_projection {A B R : Type*} [Fintype A] [Fintype B]
    [AddCommMonoid R] (P : A → B → Prop) (w : A → R)
    (unique : ∀ a b b', P a b → P a b' → b = b') :
    (∑ a : A, ∑ b : B, if P a b then w a else 0) =
      ∑ a : A, if ∃ b, P a b then w a else 0 := by
  classical
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : ∃ b, P a b
  · obtain ⟨b, hb⟩ := h
    rw [Finset.sum_eq_single b]
    · have hex : ∃ b', P a b' := ⟨b, hb⟩
      simp only [hb, hex, ite_true]
    · intro b' _ hne
      have h' : ¬P a b' := fun hb' => hne (unique a b' b hb' hb)
      simp only [h', ite_false]
    · simp
  · have hn (b : B) : ¬P a b := fun hb => h ⟨b, hb⟩
    simp [hn]

/-- When the witness multiplicity is bounded, subset counts recover the
nonemptiness bit in every characteristic. -/
theorem bounded_ambiguity_indicator {R : Type*} [CommRing R]
    (m cap : ℕ) (hm : m ≤ cap) :
    (1 : R) - (∑ j ∈ Finset.range (cap + 1), (-1 : R) ^ j * (m.choose j : R)) =
      if m = 0 then 0 else 1 := by
  have hsum :
      (∑ j ∈ Finset.range (cap + 1), (-1 : R) ^ j * (m.choose j : R)) =
        ∑ j ∈ Finset.range (m + 1), (-1 : R) ^ j * (m.choose j : R) := by
    symm
    apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hm))
    intro j _ hnot
    simp only [Finset.mem_range, not_lt] at hnot
    have hj : m < j := by omega
    rw [Nat.choose_eq_zero_of_lt hj, Nat.cast_zero, mul_zero]
  have hpow :
      (∑ j ∈ Finset.range (m + 1), (-1 : R) ^ j * (m.choose j : R)) =
        ((-1 : R) + 1)^m := by
    simpa only [one_pow, mul_one] using (add_pow (-1 : R) 1 m).symm
  rw [hsum, hpow, neg_add_cancel]
  cases m <;> simp

#print axioms weighted_syndrome_join
#print axioms child_mem_boundary
#print axioms weighted_unambiguous_projection
#print axioms bounded_ambiguity_indicator

end PEqualNP.Research.AffineScanWitness
