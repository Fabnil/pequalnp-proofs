import HammingBandInterpolation

namespace PEqualNP.ResolutionCover.SliceComparator

open scoped BigOperators

variable {m : ℕ}

/-- Test whether the original weight lies below the next multiple of k. -/
def roundedBandThresholds (k : ℕ) (X : Fin m → Bool) (j : Fin (m/k)) : Bool :=
  decide (hammingWeight X < k*(j.val+1))

/-- The jth threshold has a block of k copies. -/
def roundedBandBlocks (k : ℕ) (X : Fin m → Bool) (a : Fin ((m/k)*k)) : Bool :=
  roundedBandThresholds k X (finProdFinEquiv.symm a : Fin (m/k) × Fin k).1

@[simp] theorem roundedBandBlocks_apply (k : ℕ) (X : Fin m → Bool)
    (j : Fin (m/k)) (i : Fin k) :
    roundedBandBlocks k X (finProdFinEquiv (j,i)) = roundedBandThresholds k X j := by
  simp [roundedBandBlocks]

def roundedBandSize (m k : ℕ) : ℕ :=
  m+((m/k)*k+(k-1-m%k))

/-- Keep the data bits, then append the duplicated thresholds and zeroes. -/
def roundedBandInput (k : ℕ) (X : Fin m → Bool) : Fin (roundedBandSize m k) → Bool :=
  Fin.addCases X (Fin.addCases (roundedBandBlocks k X) (fun _ : Fin (k-1-m%k) => false))

@[simp] theorem roundedBandInput_raw (k : ℕ) (X : Fin m → Bool) (i : Fin m) :
    roundedBandInput k X (i.castAdd ((m/k)*k+(k-1-m%k))) = X i := by
  simp [roundedBandInput]

@[simp] theorem roundedBandInput_block (k : ℕ) (X : Fin m → Bool) (a : Fin ((m/k)*k)) :
    roundedBandInput k X (Fin.natAdd m (a.castAdd (k-1-m%k))) = roundedBandBlocks k X a := by
  simp [roundedBandInput]

@[simp] theorem roundedBandInput_zero (k : ℕ) (X : Fin m → Bool) (a : Fin (k-1-m%k)) :
    roundedBandInput k X (Fin.natAdd m (Fin.natAdd ((m/k)*k) a)) = false := by
  simp [roundedBandInput]

theorem roundedBandInput_recover (k : ℕ) (X : Fin m → Bool) :
    (fun i : Fin m => roundedBandInput k X (i.castAdd ((m/k)*k+(k-1-m%k)))) = X :=
  funext (roundedBandInput_raw k X)

theorem roundedBandSize_eq (m k : ℕ) (positive : 0 < k) :
    roundedBandSize m k = 2*(k*(m/k))+(k-1) := by
  have split := Nat.mod_add_div m k
  have rem := Nat.mod_lt m positive
  rw [roundedBandSize, Nat.mul_comm (m/k) k]
  omega

private theorem weight_eq_sum {n : ℕ} (X : Fin n → Bool) :
    hammingWeight X = ∑ i, (X i).toNat := by
  have bit (i : Fin n) : (X i).toNat = if X i = true then 1 else 0 := by
    cases X i <;> rfl
  simp_rw [bit]
  rw [← Finset.sum_filter]
  simp [hammingWeight]

private theorem weight_join {a b : ℕ} (X : Fin a → Bool) (Y : Fin b → Bool) :
    hammingWeight (Fin.addCases X Y) = hammingWeight X+hammingWeight Y := by
  simp [weight_eq_sum, Fin.sum_univ_add]

private theorem weight_le (X : Fin m → Bool) : hammingWeight X ≤ m :=
  (Finset.card_filter_le _ _).trans_eq (by simp)

private theorem thresholds_weight {k : ℕ} (positive : 0 < k) (X : Fin m → Bool) :
    hammingWeight (roundedBandThresholds k X) = m/k - hammingWeight X/k := by
  let q := hammingWeight X/k
  have qle : q ≤ m/k := Nat.div_le_div_right (weight_le X)
  have threshold (j : Fin (m/k)) : roundedBandThresholds k X j = decide (q ≤ j.val) := by
    unfold roundedBandThresholds
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    rw [Nat.mul_comm k (j.val+1), ← Nat.div_lt_iff_lt_mul positive]
    change q < j.val+1 ↔ q ≤ j.val
    omega
  have selected : (Finset.univ.filter (fun j => roundedBandThresholds k X j = true)) =
      (Finset.univ.filter (fun j : Fin (m/k) => j.val < q))ᶜ := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_compl,Finset.mem_univ,true_and,
      threshold,decide_eq_true_eq,Nat.not_lt]
  rw [hammingWeight, selected, Finset.card_compl, Fintype.card_fin,
    Fin.card_filter_val_lt, min_eq_right qle]

private theorem blocks_weight (k : ℕ) (X : Fin m → Bool) :
    hammingWeight (roundedBandBlocks k X) = k*hammingWeight (roundedBandThresholds k X) := by
  rw [weight_eq_sum (roundedBandBlocks k X), weight_eq_sum (roundedBandThresholds k X)]
  calc
    _ = ∑ ji : Fin (m/k) × Fin k, (roundedBandThresholds k X ji.1).toNat :=
      Fintype.sum_equiv finProdFinEquiv.symm _ _ (fun _ => rfl)
    _ = ∑ j : Fin (m/k), k*(roundedBandThresholds k X j).toNat := by
      rw [Fintype.sum_prod_type]
      simp
    _ = _ := by rw [Finset.mul_sum]

theorem roundedBandInput_weight {k : ℕ} (positive : 0 < k) (X : Fin m → Bool) :
    hammingWeight (roundedBandInput k X) = k*(m/k)+hammingWeight X%k := by
  have qle := Nat.div_le_div_right (c := k) (weight_le X)
  have split := Nat.mod_add_div (hammingWeight X) k
  have added : k*(m/k-hammingWeight X/k)+k*(hammingWeight X/k) = k*(m/k) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel qle]
  change hammingWeight (Fin.addCases X (Fin.addCases (roundedBandBlocks k X)
    (fun _ : Fin (k-1-m%k) => false))) = _
  rw [weight_join, weight_join, blocks_weight, thresholds_weight positive]
  have zero : hammingWeight (n := k-1-m%k) (fun _ => false) = 0 := by simp [hammingWeight]
  rw [zero]
  omega

/-- The padded word lies on the central band of width k−1. -/
theorem roundedBandInput_inside {k : ℕ} (positive : 0 < k) (X : Fin m → Bool) :
    OnHammingBand (k*(m/k)) (k-1) (roundedBandInput k X) := by
  unfold OnHammingBand
  rw [roundedBandInput_weight positive]
  have rem := Nat.mod_lt (hammingWeight X) positive
  omega

end PEqualNP.ResolutionCover.SliceComparator
