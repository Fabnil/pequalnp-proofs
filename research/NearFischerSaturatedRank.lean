import NearFischerRank

namespace PEqualNP.ResolutionCover.SliceComparator

variable {n : ℕ}

def nearFischerSaturatedRank (f : (Fin n → Bool) → Bool) (δ : (Fin n → Bool) → ℕ)
    (X : Fin n → Bool) : ℕ :=
  max (nearFischerRank f X - 1) (δ X)

def nearFischerSaturatedThreshold (f : (Fin n → Bool) → Bool) (δ : (Fin n → Bool) → ℕ)
    (t : ℕ) (X : Fin n → Bool) : Bool :=
  decide (t ≤ nearFischerSaturatedRank f δ X)

def nearFischerSaturatedGuard (f : (Fin n → Bool) → Bool) (δ : (Fin n → Bool) → ℕ)
    (t : ℕ) (X : Fin n → Bool) : Bool :=
  nearFischerSaturatedThreshold f δ (t+1) X || (nearFischerSaturatedThreshold f δ t X && f X)

theorem nearFischerSaturatedRank_bounds (f : (Fin n → Bool) → Bool) (δ : (Fin n → Bool) → ℕ)
    (dominated : ∀ X, δ X ≤ nearFischerRank f X) (X : Fin n → Bool) :
    nearFischerRank f X - 1 ≤ nearFischerSaturatedRank f δ X ∧
      nearFischerSaturatedRank f δ X ≤ nearFischerRank f X :=
  ⟨le_max_left _ _, max_le (Nat.sub_le _ _) (dominated X)⟩

theorem nearFischerSaturatedRank_lt (f : (Fin n → Bool) → Bool) (δ : (Fin n → Bool) → ℕ)
    {M : ℕ} (room : n < 2*M) (cap : ∀ X, δ X < M) (X : Fin n → Bool) :
    nearFischerSaturatedRank f δ X < M := by
  have weight : hammingWeight X ≤ n :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp)
  have offset := nearFischerOffset_le f
  have jCap : nearFischerRank f X ≤ M := by
    unfold nearFischerRank
    omega
  have positive : 0 < M := Nat.zero_lt_of_lt (cap X)
  exact max_lt (by omega) (cap X)

theorem nearFischerSaturatedRank_mono (f : (Fin n → Bool) → Bool) (δ : (Fin n → Bool) → ℕ)
    (δMono : Monotone δ) : Monotone (nearFischerSaturatedRank f δ) := by
  intro X Y order
  exact max_le_max (Nat.sub_le_sub_right (nearFischerRank_mono f order) 1) (δMono order)

theorem nearFischerSaturatedRank_lt_of_drop (f : (Fin n → Bool) → Bool) (δ : (Fin n → Bool) → ℕ)
    (increases : ∀ ⦃X Y⦄, X ≤ Y → f X = true → f Y = false → δ X < δ Y)
    {X Y : Fin n → Bool} (order : X ≤ Y) (one : f X = true) (zero : f Y = false) :
    nearFischerSaturatedRank f δ X < nearFischerSaturatedRank f δ Y := by
  have next := increases order one zero
  have up := nearFischerRank_lt_of_drop f order one zero
  unfold nearFischerSaturatedRank
  refine max_lt ?_ (next.trans_le (le_max_right _ _))
  by_cases bottom : nearFischerRank f X = 0
  · apply lt_of_lt_of_le _ (le_max_right (nearFischerRank f Y - 1) (δ Y))
    omega
  · apply lt_of_lt_of_le _ (le_max_left (nearFischerRank f Y - 1) (δ Y))
    omega

theorem nearFischerSaturatedThreshold_eq_true (f : (Fin n → Bool) → Bool) (δ : (Fin n → Bool) → ℕ)
    (t : ℕ) (X : Fin n → Bool) :
    nearFischerSaturatedThreshold f δ t X = true ↔ t ≤ nearFischerSaturatedRank f δ X := by
  unfold nearFischerSaturatedThreshold
  rw [decide_eq_true_eq]

theorem nearFischerSaturatedThreshold_true_iff (f : (Fin n → Bool) → Bool) (δ : (Fin n → Bool) → ℕ)
    (t : ℕ) (positive : 0 < t) (X : Fin n → Bool) :
    nearFischerSaturatedThreshold f δ t X = true ↔ t+1 ≤ nearFischerRank f X ∨ t ≤ δ X := by
  rw [nearFischerSaturatedThreshold_eq_true, nearFischerSaturatedRank, le_max_iff]
  apply or_congr_left
  constructor <;> intro bound <;> omega

theorem nearFischerSaturatedGuard_true_iff (f : (Fin n → Bool) → Bool) (δ : (Fin n → Bool) → ℕ)
    (t : ℕ) (X : Fin n → Bool) :
    nearFischerSaturatedGuard f δ t X = true ↔ t+1 ≤ nearFischerSaturatedRank f δ X ∨
      (t ≤ nearFischerSaturatedRank f δ X ∧ f X = true) := by
  simp only [nearFischerSaturatedGuard, Bool.or_eq_true, Bool.and_eq_true, nearFischerSaturatedThreshold_eq_true]

theorem nearFischerSaturatedThreshold_mono (f : (Fin n → Bool) → Bool) (δ : (Fin n → Bool) → ℕ)
    (δMono : Monotone δ) (t : ℕ) : Monotone (nearFischerSaturatedThreshold f δ t) := by
  intro X Y order
  apply Bool.le_iff_imp.mpr
  simp only [nearFischerSaturatedThreshold_eq_true]
  exact fun on => on.trans (nearFischerSaturatedRank_mono f δ δMono order)

theorem nearFischerSaturatedGuard_mono (f : (Fin n → Bool) → Bool) (δ : (Fin n → Bool) → ℕ)
    (δMono : Monotone δ)
    (increases : ∀ ⦃X Y⦄, X ≤ Y → f X = true → f Y = false → δ X < δ Y)
    (t : ℕ) : Monotone (nearFischerSaturatedGuard f δ t) := by
  intro X Y order
  apply Bool.le_iff_imp.mpr
  simp only [nearFischerSaturatedGuard_true_iff]
  intro on
  have rankMono := nearFischerSaturatedRank_mono f δ δMono order
  rcases on with above | ⟨atLeast, one⟩
  · exact Or.inl (above.trans rankMono)
  · cases output : f Y
    · have rise := nearFischerSaturatedRank_lt_of_drop f δ increases order one output
      exact Or.inl (by omega)
    · exact Or.inr ⟨atLeast.trans rankMono, rfl⟩

private theorem nearFischerRank_eq_oneOffset (f : (Fin n → Bool) → Bool)
    (bottom : f (fun _ => false) = true) (X : Fin n → Bool) :
    nearFischerRank f X = (hammingWeight X + 1 - (f X).toNat)/2 := by
  have offset : nearFischerOffset f = 1 := congrArg Bool.toNat bottom
  rw [nearFischerRank, offset]

/-- An internal saturated threshold can vary only on three adjacent slices. -/
theorem nearFischerSaturatedThreshold_band (f : (Fin n → Bool) → Bool) (δ : (Fin n → Bool) → ℕ)
    (bottom : f (fun _ => false) = true) (dominated : ∀ X, δ X ≤ nearFischerRank f X)
    (t : ℕ) (positive : 0 < t) :
    nearFischerSaturatedThreshold f δ t =
      bandExtension (2*t-1) 2 (nearFischerSaturatedThreshold f δ t) := by
  funext X
  obtain ⟨lower, upper⟩ := nearFischerSaturatedRank_bounds f δ dominated X
  rw [nearFischerRank_eq_oneOffset f bottom X] at lower upper
  simp only [bandExtension]
  split <;> rename_i outside
  · apply Bool.eq_false_of_not_eq_true
    rw [nearFischerSaturatedThreshold_eq_true]
    omega
  · split
    · rfl
    · rw [nearFischerSaturatedThreshold_eq_true]
      have bit : (f X).toNat ≤ 1 := by cases f X <;> decide
      omega

/-- A saturated guard can vary only on weights 2*t, 2*t+1, and 2*t+2. -/
theorem nearFischerSaturatedGuard_band (f : (Fin n → Bool) → Bool) (δ : (Fin n → Bool) → ℕ)
    (bottom : f (fun _ => false) = true) (dominated : ∀ X, δ X ≤ nearFischerRank f X) (t : ℕ) :
    nearFischerSaturatedGuard f δ t = bandExtension (2*t) 2 (nearFischerSaturatedGuard f δ t) := by
  funext X
  obtain ⟨lower, upper⟩ := nearFischerSaturatedRank_bounds f δ dominated X
  rw [nearFischerRank_eq_oneOffset f bottom X] at lower upper
  simp only [bandExtension]
  split <;> rename_i outside
  · apply Bool.eq_false_of_not_eq_true
    rw [nearFischerSaturatedGuard_true_iff]
    revert lower upper
    cases f X <;> simp [Bool.toNat] <;> omega
  · split
    · rfl
    · rw [nearFischerSaturatedGuard_true_iff]
      revert lower upper
      cases f X <;> simp [Bool.toNat] <;> omega

theorem nearFischerSaturatedGuard_eq_of_rank (f : (Fin n → Bool) → Bool) (δ : (Fin n → Bool) → ℕ)
    (t : ℕ) (X : Fin n → Bool) (rank : nearFischerSaturatedRank f δ X = t) :
    nearFischerSaturatedGuard f δ t X = f X := by
  simp [nearFischerSaturatedGuard, nearFischerSaturatedThreshold, rank]

theorem nearFischerSaturatedGuard_reconstruct (f : (Fin n → Bool) → Bool) (δ : (Fin n → Bool) → ℕ)
    (t : ℕ) (X : Fin n → Bool) :
    (nearFischerSaturatedGuard f δ t X && !nearFischerSaturatedThreshold f δ (t+1) X) =
      (decide (nearFischerSaturatedRank f δ X = t) && f X) := by
  by_cases above : t+1 ≤ nearFischerSaturatedRank f δ X
  · have different : nearFischerSaturatedRank f δ X ≠ t := by omega
    simp [nearFischerSaturatedGuard, nearFischerSaturatedThreshold, above, different]
  · by_cases below : t ≤ nearFischerSaturatedRank f δ X
    · have rank : nearFischerSaturatedRank f δ X = t := by omega
      simp [nearFischerSaturatedGuard, nearFischerSaturatedThreshold, rank]
    · have different : nearFischerSaturatedRank f δ X ≠ t := by omega
      simp [nearFischerSaturatedGuard, nearFischerSaturatedThreshold, above, below, different]

end PEqualNP.ResolutionCover.SliceComparator
