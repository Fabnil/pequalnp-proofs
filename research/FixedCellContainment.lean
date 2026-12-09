import Mathlib

namespace PEqualNP.Research.FixedCellContainment

/-- A causal query policy replays every query in the recorded live prefix
using only the positions of those live queries and the first live replies. -/
theorem deterministic_prefix_replay {α : Type*}
    (query : ℕ → (ℕ → Bool) → α) (live : α → Bool) (reply : ℕ → Bool)
    (marked : Finset ℕ) (last : ℕ)
    (causal : ∀ (i : ℕ) (a b : ℕ → Bool), (∀ j < i, a j = b j) → query i a = query i b)
    (hbound : ∀ i ∈ marked, i ≤ last)
    (hzero : ∀ i, live (query i reply) = false → reply i = false)
    (hbefore : ∀ j < last, live (query j reply) = true → j ∈ marked) :
    ∀ i ∈ marked,
      query i (fun j => if j ∈ marked ∧ j < last then reply j else false) = query i reply := by
  intro i hi
  apply causal
  intro j hj
  have hjlast : j < last := hj.trans_le (hbound i hi)
  by_cases hmarked : j ∈ marked
  · simp [hmarked, hjlast]
  · have hnotlive : live (query j reply) = false := by
      cases hlive : live (query j reply)
      · rfl
      · exact (hmarked (hbefore j hjlast hlive)).elim
    simp [hmarked, hzero j hnotlive]

private theorem sub_mul_le_sub_mul (r k B : ℕ) (hr : r ≤ k) (hk : k ≤ B) :
    (k - r) * B ≤ (B - r) * k := by
  have hleft : (k - r) * B + r * B = k * B := by rw [← Nat.add_mul, Nat.sub_add_cancel hr]
  have hright : (B - r) * k + r * k = B * k := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (hr.trans hk)]
  have hmon : r * k ≤ r * B := Nat.mul_le_mul_left r hk
  rw [mul_comm B k] at hright
  omega

/-- Sampling without replacement is no more likely to contain prescribed
distinct locations than the corresponding power of the sampling density. -/
theorem falling_factorial_density (r k B : ℕ) (hr : r ≤ k) (hk : k ≤ B) :
    k.descFactorial r * B ^ r ≤ B.descFactorial r * k ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hprev := ih (Nat.le_of_succ_le hr)
    have hstep := sub_mul_le_sub_mul r k B (Nat.le_of_succ_le hr) hk
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
    calc
      (k - r) * k.descFactorial r * (B ^ r * B)
          = (k.descFactorial r * B ^ r) * ((k - r) * B) := by ac_rfl
      _ ≤ (B.descFactorial r * k ^ r) * ((B - r) * k) := Nat.mul_le_mul hprev hstep
      _ = (B - r) * B.descFactorial r * (k ^ r * k) := by ac_rfl

/-- The same bound stated directly as a count of admissible masks. -/
theorem count_masks_containing {α : Type*} [DecidableEq α]
    (required pool : Finset α) (k : ℕ)
    (hsub : required ⊆ pool) (hk : k ≤ pool.card) :
    ((pool.powersetCard k).filter (fun s => required ⊆ s)).card * pool.card ^ required.card ≤
      (pool.powersetCard k).card * k ^ required.card := by
  by_cases hr : required.card ≤ k
  · rw [Finset.card_filter_powersetCard_subset required pool k hsub hr,
      Finset.card_powersetCard]
    let r := required.card
    let B := pool.card
    change (B - r).choose (k - r) * B ^ r ≤ B.choose k * k ^ r
    have hidentity :
        (B - r).choose (k - r) * B.descFactorial r =
          B.choose k * k.descFactorial r := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
      calc
        _ = (B.choose r * (B - r).choose (k - r)) * r.factorial := by ac_rfl
        _ = (B.choose k * k.choose r) * r.factorial := by
          rw [← Nat.choose_mul (n := B) (k := k) hr]
        _ = _ := by ac_rfl
    have hpositive : 0 < B.descFactorial r :=
      Nat.pos_of_ne_zero (fun hz => (not_lt_of_ge (hr.trans hk)) (Nat.descFactorial_eq_zero_iff_lt.mp hz))
    apply (Nat.le_of_mul_le_mul_right · hpositive)
    calc
      ((B - r).choose (k - r) * B ^ r) * B.descFactorial r =
          ((B - r).choose (k - r) * B.descFactorial r) * B ^ r := by ac_rfl
      _ = (B.choose k * k.descFactorial r) * B ^ r := by rw [hidentity]
      _ = B.choose k * (k.descFactorial r * B ^ r) := by ac_rfl
      _ ≤ B.choose k * (B.descFactorial r * k ^ r) :=
        Nat.mul_le_mul_left _ (falling_factorial_density r k B hr hk)
      _ = (B.choose k * k ^ r) * B.descFactorial r := by ac_rfl
  · have hfilter : (pool.powersetCard k).filter (fun s => required ⊆ s) = ∅ := by
      ext s
      simp only [Finset.notMem_empty, iff_false]
      intro hs
      have hcard := Finset.card_le_card (Finset.mem_filter.mp hs).2
      rw [(Finset.mem_powersetCard.mp (Finset.mem_filter.mp hs).1).2] at hcard
      exact hr hcard
    simp [hfilter]

end PEqualNP.Research.FixedCellContainment

#print axioms PEqualNP.Research.FixedCellContainment.deterministic_prefix_replay
#print axioms PEqualNP.Research.FixedCellContainment.falling_factorial_density
#print axioms PEqualNP.Research.FixedCellContainment.count_masks_containing
