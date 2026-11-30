import HammingBandInterpolation

namespace PEqualNP.ResolutionCover.SliceComparator

variable {n : ℕ}

def nearFischerOffset (f : (Fin n → Bool) → Bool) : ℕ :=
  (f fun _ => false).toNat

/-- The weight rank uses the value at the bottom of the cube as its offset. -/
def nearFischerRank (f : (Fin n → Bool) → Bool) (X : Fin n → Bool) : ℕ :=
  (hammingWeight X + nearFischerOffset f - (f X).toNat)/2

def nearFischerThreshold (f : (Fin n → Bool) → Bool) (t : ℕ) (X : Fin n → Bool) : Bool :=
  decide (t ≤ nearFischerRank f X)

def nearFischerGuard (f : (Fin n → Bool) → Bool) (t : ℕ) (X : Fin n → Bool) : Bool :=
  nearFischerThreshold f (t+1) X || (nearFischerThreshold f t X && f X)

private theorem toNat_le_one (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide

theorem nearFischerOffset_le (f : (Fin n → Bool) → Bool) : nearFischerOffset f ≤ 1 :=
  toNat_le_one _

private theorem hammingWeight_strict {X Y : Fin n → Bool} (ordered : X ≤ Y) (different : X ≠ Y) :
    hammingWeight X < hammingWeight Y := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro i member
    have xTrue := (Finset.mem_filter.mp member).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Bool.le_iff_imp.mp (ordered i)) xTrue⟩
  · intro eq
    apply different
    funext i
    have mem : i ∈ Finset.univ.filter (fun k => X k = true) ↔
        i ∈ Finset.univ.filter (fun k => Y k = true) := by rw [eq]
    exact Bool.eq_iff_iff.mpr (by simpa using mem)

private theorem hammingWeight_zero_word {X : Fin n → Bool} (zero : hammingWeight X = 0) :
    X = fun _ => false := by
  funext i
  cases bit : X i with
  | false => rfl
  | true =>
      have empty := Finset.card_eq_zero.mp zero
      have mem : i ∈ Finset.univ.filter (fun j => X j = true) := by simp [bit]
      simp [empty] at mem

private theorem nearFischerRank_no_underflow (f : (Fin n → Bool) → Bool) (X : Fin n → Bool) :
    (f X).toNat ≤ hammingWeight X + nearFischerOffset f := by
  by_cases zero : hammingWeight X = 0
  · rw [hammingWeight_zero_word zero]
    exact Nat.le_add_left _ _
  · have bit := toNat_le_one (f X)
    omega

theorem nearFischerRank_mono (f : (Fin n → Bool) → Bool) : Monotone (nearFischerRank f) := by
  intro X Y ordered
  by_cases same : X = Y
  · simp [same]
  · have strict := hammingWeight_strict ordered same
    have vX := toNat_le_one (f X)
    have vY := toNat_le_one (f Y)
    unfold nearFischerRank
    omega

theorem nearFischerRank_lt_of_drop (f : (Fin n → Bool) → Bool) {X Y : Fin n → Bool}
    (ordered : X ≤ Y) (one : f X = true) (zero : f Y = false) :
    nearFischerRank f X < nearFischerRank f Y := by
  have different : X ≠ Y := by
    intro same
    simp [same, zero] at one
  have weight := hammingWeight_strict ordered different
  have safe := nearFischerRank_no_underflow f X
  unfold nearFischerRank
  rw [one, zero]
  change (hammingWeight X + nearFischerOffset f - 1)/2 <
    (hammingWeight Y + nearFischerOffset f - 0)/2
  have safeOne : 1 ≤ hammingWeight X + nearFischerOffset f := by
    simpa [one, Bool.toNat] using safe
  omega

theorem nearFischerRank_fits_iff (f : (Fin n → Bool) → Bool) (M : ℕ) :
    (∀ X, nearFischerRank f X < M) ↔ n + nearFischerOffset f < 2*M + (f fun _ => true).toNat := by
  let top : Fin n → Bool := fun _ => true
  have topRank : nearFischerRank f top < M ↔ n + nearFischerOffset f < 2*M + (f top).toNat := by
    have safe := nearFischerRank_no_underflow f top
    have weight : hammingWeight top = n := by simp [hammingWeight, top]
    unfold nearFischerRank
    rw [weight] at safe ⊢
    omega
  refine ⟨fun fits => topRank.mp (fits top), fun room X => ?_⟩
  have ordered : X ≤ top := fun i => Bool.le_true (X i)
  exact (nearFischerRank_mono f ordered).trans_lt (topRank.mpr room)

theorem nearFischerRank_fits_log2_iff (f : (Fin n → Bool) → Bool) :
    (∀ X, nearFischerRank f X < 2^n.log2) ↔
      n+1 < 2*2^n.log2 ∨ f (fun _ => false) = false ∨ f (fun _ => true) = true := by
  have room : n < 2*2^n.log2 := by
    simpa only [pow_succ, Nat.mul_comm] using (Nat.lt_log2_self (n := n))
  rw [nearFischerRank_fits_iff]
  unfold nearFischerOffset
  cases f (fun _ => false) <;> cases f (fun _ => true) <;> simp [Bool.toNat] <;> omega

theorem nearFischerThreshold_true_iff (f : (Fin n → Bool) → Bool) (t : ℕ) (X : Fin n → Bool) :
    nearFischerThreshold f t X = true ↔ 2*t + (f X).toNat ≤ hammingWeight X + nearFischerOffset f := by
  have safe := nearFischerRank_no_underflow f X
  unfold nearFischerThreshold
  rw [decide_eq_true_eq]
  unfold nearFischerRank
  rw [Nat.le_div_iff_mul_le (by decide : 0 < (2 : ℕ))]
  omega

theorem nearFischerGuard_true_iff (f : (Fin n → Bool) → Bool) (t : ℕ) (X : Fin n → Bool) :
    nearFischerGuard f t X = true ↔ 2*t+2 ≤ hammingWeight X + nearFischerOffset f + (f X).toNat := by
  simp only [nearFischerGuard, Bool.or_eq_true, Bool.and_eq_true, nearFischerThreshold_true_iff]
  cases f X <;> simp [Bool.toNat] <;> omega

theorem nearFischerThreshold_mono (f : (Fin n → Bool) → Bool) (t : ℕ) :
    Monotone (nearFischerThreshold f t) := by
  intro X Y ordered
  apply Bool.le_iff_imp.mpr
  intro yes
  unfold nearFischerThreshold at yes ⊢
  simp only [decide_eq_true_eq] at yes ⊢
  exact yes.trans (nearFischerRank_mono f ordered)

theorem nearFischerGuard_mono (f : (Fin n → Bool) → Bool) (t : ℕ) :
    Monotone (nearFischerGuard f t) := by
  intro X Y ordered
  by_cases same : X = Y
  · simp [same]
  · apply Bool.le_iff_imp.mpr
    simp only [nearFischerGuard_true_iff]
    have weight := hammingWeight_strict ordered same
    have bitX := toNat_le_one (f X)
    omega

/-- An internal threshold is constant away from a single slice. -/
theorem nearFischerThreshold_band (f : (Fin n → Bool) → Bool) (t : ℕ) (positive : 0 < t) :
    nearFischerThreshold f t =
      bandExtension (2*t-nearFischerOffset f) 0 (fun X => !f X) := by
  funext X
  apply Bool.eq_iff_iff.mpr
  rw [nearFischerThreshold_true_iff]
  have offset := nearFischerOffset_le f
  have value := toNat_le_one (f X)
  simp only [bandExtension, Nat.add_zero]
  split <;> rename_i order
  · simp only [Bool.false_eq_true, iff_false]
    omega
  · split <;> rename_i boundary
    · cases f X <;> simp [Bool.toNat] <;> omega
    · simp only [iff_true]
      omega

/-- The guard retaining the value of the function on rank t has one slice. -/
theorem nearFischerGuard_band (f : (Fin n → Bool) → Bool) (t : ℕ) :
    nearFischerGuard f t = bandExtension (2*t+1-nearFischerOffset f) 0 f := by
  funext X
  apply Bool.eq_iff_iff.mpr
  rw [nearFischerGuard_true_iff]
  have offset := nearFischerOffset_le f
  have value := toNat_le_one (f X)
  simp only [bandExtension, Nat.add_zero]
  split <;> rename_i order
  · simp only [Bool.false_eq_true, iff_false]
    omega
  · split <;> rename_i boundary
    · cases f X <;> simp [Bool.toNat] <;> omega
    · simp only [iff_true]
      omega

theorem nearFischerGuard_eq_of_rank (f : (Fin n → Bool) → Bool) (t : ℕ) (X : Fin n → Bool)
    (rank : nearFischerRank f X = t) : nearFischerGuard f t X = f X := by
  simp [nearFischerGuard, nearFischerThreshold, rank]

theorem nearFischerGuard_reconstruct (f : (Fin n → Bool) → Bool) (t : ℕ) (X : Fin n → Bool) :
    (nearFischerGuard f t X && !nearFischerThreshold f (t+1) X) =
      (decide (nearFischerRank f X = t) && f X) := by
  by_cases above : t+1 ≤ nearFischerRank f X
  · have different : nearFischerRank f X ≠ t := by omega
    simp [nearFischerGuard, nearFischerThreshold, above, different]
  · by_cases below : t ≤ nearFischerRank f X
    · have rank : nearFischerRank f X = t := by omega
      simp [nearFischerGuard, nearFischerThreshold, rank]
    · have different : nearFischerRank f X ≠ t := by omega
      simp [nearFischerGuard, nearFischerThreshold, above, below, different]

end PEqualNP.ResolutionCover.SliceComparator
