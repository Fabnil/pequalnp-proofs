import Mathlib

namespace PEqualNP.Research.BinaryThresholdCoefficient

open Finset
open scoped BigOperators

/-- Sign of the Boolean Möbius weight, with input coded in numerical order. -/
def cubeSign (K : Type*) [Ring K] : ℕ → ℕ → K
  | 0, _ => 1
  | r + 1, i => if i % 2 = 0 then -cubeSign K r (i / 2) else cubeSign K r (i / 2)

@[simp] theorem cubeSign_even (K : Type*) [Ring K] (r j : ℕ) :
    cubeSign K (r + 1) (2 * j) = -cubeSign K r j := by
  have hm : (2 * j) % 2 = 0 := by omega
  have hd : (2 * j) / 2 = j := by omega
  simp [cubeSign, hm, hd]

@[simp] theorem cubeSign_odd (K : Type*) [Ring K] (r j : ℕ) :
    cubeSign K (r + 1) (2 * j + 1) = cubeSign K r j := by
  have hd : (2 * j + 1) / 2 = j := by omega
  simp [cubeSign, hd]

theorem cubeSign_ne_zero (K : Type*) [Ring K] [Nontrivial K] (r i : ℕ) :
    cubeSign K r i ≠ 0 := by
  induction r generalizing i with
  | zero => simp [cubeSign]
  | succ r ih =>
    simp only [cubeSign]
    split <;> simp [ih]

/-- The full multilinear Möbius coefficient of the bit recognizing i ≥ t. -/
def thresholdCoeff (K : Type*) [Ring K] (r t : ℕ) : K :=
  ∑ i ∈ range (2 ^ r), if t ≤ i then cubeSign K r i else 0

private theorem sum_range_pairs {K : Type*} [AddCommMonoid K] (n : ℕ) (F : ℕ → K) :
    (∑ i ∈ range (2 * n), F i) = ∑ j ∈ range n, (F (2 * j) + F (2 * j + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, sum_range_succ, sum_range_succ, ih,
      sum_range_succ]
    ac_rfl

private theorem threshold_pair (K : Type*) [Ring K] (r t j : ℕ) :
    (if t ≤ 2 * j then cubeSign K (r + 1) (2 * j) else 0) +
      (if t ≤ 2 * j + 1 then cubeSign K (r + 1) (2 * j + 1) else 0) =
        if t = 2 * j + 1 then cubeSign K r j else 0 := by
  rw [cubeSign_even, cubeSign_odd]
  by_cases h₀ : t ≤ 2 * j
  · have h₁ : t ≤ 2 * j + 1 := by omega
    have hn : t ≠ 2 * j + 1 := by omega
    simp [h₀, h₁, hn]
  · by_cases h₁ : t ≤ 2 * j + 1
    · have he : t = 2 * j + 1 := by omega
      simp [he]
    · have hn : t ≠ 2 * j + 1 := by omega
      simp [h₀, h₁, hn]

/-- All complete adjacent LSB pairs cancel. An odd cutoff leaves one unpaired term. -/
theorem thresholdCoeff_succ (K : Type*) [Ring K] (r t : ℕ) :
    thresholdCoeff K (r + 1) t =
      if t % 2 = 1 ∧ t < 2 ^ (r + 1) then cubeSign K (r + 1) t else 0 := by
  unfold thresholdCoeff
  rw [pow_succ, mul_comm (2 ^ r) 2, sum_range_pairs]
  simp only [threshold_pair]
  by_cases h : t % 2 = 1 ∧ t < 2 * 2 ^ r
  · have ht : t = 2 * (t / 2) + 1 := by omega
    have hj : t / 2 ∈ range (2 ^ r) := by
      apply mem_range.mpr
      have := h.2
      omega
    rw [ite_eq_left h, sum_eq_single (t / 2)]
    · rw [ite_eq_left ht]
      conv_rhs => rw [ht]
      simp
    · intro j hj' hne
      have hn : t ≠ 2 * j + 1 := by omega
      simp [hn]
    · exact False.elim ∘ fun hn => hn hj
  · rw [ite_eq_right h]
    apply sum_eq_zero
    intro j hj
    have hj' := mem_range.mp hj
    have hn : t ≠ 2 * j + 1 := by
      intro he
      apply h
      omega
    simp [hn]

/-- In arity at least two the identity's top bit contributes no full coefficient. -/
theorem thresholdCoeff_msb (K : Type*) [Ring K] (r : ℕ) (hr : 0 < r) :
    thresholdCoeff K (r + 1) (2 ^ r) = 0 := by
  obtain ⟨a, rfl⟩ : ∃ a, r = a + 1 := ⟨r - 1, by omega⟩
  rw [thresholdCoeff_succ]
  rw [ite_eq_right]
  rw [pow_succ]
  omega

/-- In arity one subtracting the identity gives coefficient minus one for
both constant cutoffs, and zero for the identity cutoff. -/
theorem thresholdCoeff_one_sub_identity (K : Type*) [Ring K] (t : ℕ) :
    thresholdCoeff K 1 t - thresholdCoeff K 1 1 = if t = 1 then 0 else -1 := by
  rw [show (1 : ℕ) = 0 + 1 by rfl, thresholdCoeff_succ, thresholdCoeff_succ]
  have ht : (t % 2 = 1 ∧ t < 2 ^ (0 + 1)) ↔ t = 1 := by omega
  simp only [ht]
  by_cases he : t = 1
  · simp [he]
  · simp [he, cubeSign]

/-- A cutoff differing from the midpoint costs at least the magnitude of the
cutoff's displacement, independently of how the map behaves within each half. -/
theorem cutoff_rank_loss (f : ℕ → ℕ) (w t : ℕ) (ht : t ≤ 2 * w)
    (low : ∀ i < t, f i < w)
    (high : ∀ i < 2 * w, t ≤ i → w ≤ f i ∧ f i < 2 * w) :
    max (t - w) (w - t) ≤ 2 * w - ((range (2 * w)).image f).card := by
  have hsplit : range (2 * w) = range t ∪ Ico t (2 * w) := by
    ext i
    simp only [mem_union, mem_range, mem_Ico]
    omega
  let lower := (range t).image f
  let upper := (Ico t (2 * w)).image f
  have hcard : ((range (2 * w)).image f).card ≤ lower.card + upper.card := by
    rw [hsplit, image_union]
    exact card_union_le _ _
  have low_source : lower.card ≤ t := by
    unfold lower
    exact card_image_le.trans (by simp)
  have high_source : upper.card ≤ 2 * w - t := by
    unfold upper
    exact card_image_le.trans (by simp)
  have low_target : lower.card ≤ w := by
    have hsubset : lower ⊆ range w := by
      intro a ha
      obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
      exact mem_range.mpr (low i (mem_range.mp hi))
    exact (card_le_card hsubset).trans (by simp)
  have high_target : upper.card ≤ w := by
    have hsubset : upper ⊆ Ico w (2 * w) := by
      intro a ha
      obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
      obtain ⟨ht', hw⟩ := mem_Ico.mp hi
      exact mem_Ico.mpr (high i hw ht')
    have h := card_le_card hsubset
    rw [Nat.card_Ico] at h
    omega
  omega

end PEqualNP.Research.BinaryThresholdCoefficient

#print axioms PEqualNP.Research.BinaryThresholdCoefficient.cubeSign_ne_zero
#print axioms PEqualNP.Research.BinaryThresholdCoefficient.thresholdCoeff_succ
#print axioms PEqualNP.Research.BinaryThresholdCoefficient.thresholdCoeff_msb
#print axioms PEqualNP.Research.BinaryThresholdCoefficient.thresholdCoeff_one_sub_identity
#print axioms PEqualNP.Research.BinaryThresholdCoefficient.cutoff_rank_loss
