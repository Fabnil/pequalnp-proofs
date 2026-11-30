import NearFischerRank

namespace PEqualNP.ResolutionCover.SliceComparator

variable {n M : ℕ}

/-- Vertices at which the function agrees with alternation starting at one. -/
def OnParity (f : (Fin n → Bool) → Bool) (X : Fin n → Bool) : Prop :=
  f X = decide (hammingWeight X % 2 = 0)

instance (f : (Fin n → Bool) → Bool) (X : Fin n → Bool) : Decidable (OnParity f X) :=
  inferInstanceAs (Decidable (f X = decide (hammingWeight X % 2 = 0)))

/-- A forward closed subset of the one-bit graph induced by the parity vertices. -/
structure CriticalCut (f c : (Fin n → Bool) → Bool) : Prop where
  bottom : c (fun _ => false) = true
  top : c (fun _ => true) = false
  step : ∀ ⦃X Y⦄, X ≤ Y → hammingWeight Y = hammingWeight X + 1 →
    OnParity f X → OnParity f Y → c X ≤ c Y

def criticalCutOfRank (f : (Fin n → Bool) → Bool) (R : (Fin n → Bool) → ℕ)
    (X : Fin n → Bool) : Bool :=
  decide (hammingWeight X + 1 ≤ 2*R X + (f X).toNat)

private theorem parity_step {f : (Fin n → Bool) → Bool} {X Y : Fin n → Bool}
    (next : hammingWeight Y = hammingWeight X + 1)
    (px : OnParity f X) (py : OnParity f Y) : f X ≠ f Y := by
  unfold OnParity at px py
  rw [px, py]
  by_cases even : hammingWeight X % 2 = 0
  · have odd : hammingWeight Y % 2 ≠ 0 := by omega
    simp [even, odd]
  · have nextEven : hammingWeight Y % 2 = 0 := by omega
    simp [even, nextEven]

theorem criticalCutOfRank_valid (f : (Fin n → Bool) → Bool) (R : (Fin n → Bool) → ℕ)
    (bottom : f (fun _ => false) = true) (top : f (fun _ => true) = false)
    (shape : n+1 = 2*M) (mono : Monotone R)
    (drops : ∀ ⦃X Y⦄, X ≤ Y → f X = true → f Y = false → R X < R Y)
    (cap : ∀ X, R X < M) : CriticalCut f (criticalCutOfRank f R) := by
  constructor
  · simp [criticalCutOfRank, hammingWeight, bottom, Bool.toNat]
  · have room := cap (fun _ => true)
    simp [criticalCutOfRank, hammingWeight, top, Bool.toNat]
    omega
  · intro X Y ordered next px py
    apply Bool.le_iff_imp.mpr
    simp only [criticalCutOfRank, decide_eq_true_eq]
    intro enough
    have follow := mono ordered
    have different := parity_step next px py
    cases vx : f X <;> cases vy : f Y
    · simp [vx, vy] at different
    · simp only [vx, Bool.toNat_false, Bool.toNat_true] at enough ⊢
      omega
    · have rise := drops ordered vx vy
      simp only [vx, Bool.toNat_false, Bool.toNat_true] at enough ⊢
      omega
    · simp [vx, vy] at different

def criticalScoreOfCut (f c : (Fin n → Bool) → Bool) (X : Fin n → Bool) : ℕ :=
  if OnParity f X then
    if c X = true then hammingWeight X + 1 else hammingWeight X - 1
  else hammingWeight X

def criticalRankOfCut (f c : (Fin n → Bool) → Bool) (X : Fin n → Bool) : ℕ :=
  criticalScoreOfCut f c X / 2

theorem criticalScoreOfCut_bounds (f c : (Fin n → Bool) → Bool) (X : Fin n → Bool) :
    hammingWeight X - 1 ≤ criticalScoreOfCut f c X ∧
      criticalScoreOfCut f c X ≤ hammingWeight X + 1 := by
  unfold criticalScoreOfCut
  split
  · split <;> omega
  · omega

private theorem positive_weight_of_cut_false {f c : (Fin n → Bool) → Bool}
    (cut : CriticalCut f c) {X : Fin n → Bool} (out : c X = false) : 0 < hammingWeight X := by
  by_contra! zero
  have empty := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero zero)
  have eq : X = fun _ => false := by
    funext i
    cases bit : X i
    · rfl
    · have mem : i ∈ Finset.univ.filter (fun j => X j = true) := by simp [bit]
      simp [empty] at mem
  simp [eq, cut.bottom] at out

theorem criticalScoreOfCut_parity (f c : (Fin n → Bool) → Bool) (cut : CriticalCut f c)
    (X : Fin n → Bool) : criticalScoreOfCut f c X % 2 = (f X).toNat := by
  have safe : c X = false → 0 < hammingWeight X := positive_weight_of_cut_false cut
  by_cases even : hammingWeight X % 2 = 0 <;> cases fx : f X <;> cases cx : c X <;>
    simp [criticalScoreOfCut, OnParity, even, fx, cx] at safe ⊢ <;> omega

private theorem hammingWeight_lt_of_le_ne {X Y : Fin n → Bool} (ordered : X ≤ Y)
    (different : X ≠ Y) : hammingWeight X < hammingWeight Y := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro i mem
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,
      (Bool.le_iff_imp.mp (ordered i)) (Finset.mem_filter.mp mem).2⟩
  · intro same
    apply different
    funext i
    have mem : i ∈ Finset.univ.filter (fun j => X j = true) ↔
        i ∈ Finset.univ.filter (fun j => Y j = true) := by rw [same]
    exact Bool.eq_iff_iff.mpr (by simpa using mem)

theorem criticalScoreOfCut_mono (f c : (Fin n → Bool) → Bool) (cut : CriticalCut f c) :
    Monotone (criticalScoreOfCut f c) := by
  intro X Y ordered
  by_cases same : X = Y
  · simp [same]
  have strict := hammingWeight_lt_of_le_ne ordered same
  have xBound := (criticalScoreOfCut_bounds f c X).2
  have yBound := (criticalScoreOfCut_bounds f c Y).1
  by_cases next : hammingWeight Y = hammingWeight X + 1
  · by_cases px : OnParity f X
    · by_cases py : OnParity f Y
      · have follow := cut.step ordered next px py
        cases cx : c X with
        | false =>
          have scoreX : criticalScoreOfCut f c X = hammingWeight X - 1 := by
            simp [criticalScoreOfCut, px, cx]
          rw [scoreX]
          omega
        | true =>
          have cy := (Bool.le_iff_imp.mp follow) cx
          have scoreX : criticalScoreOfCut f c X = hammingWeight X + 1 := by
            simp [criticalScoreOfCut, px, cx]
          have scoreY : criticalScoreOfCut f c Y = hammingWeight Y + 1 := by
            simp [criticalScoreOfCut, py, cy]
          rw [scoreX, scoreY]
          omega
      · have exactY : criticalScoreOfCut f c Y = hammingWeight Y := ite_eq_right py
        rw [exactY]
        omega
    · have exactX : criticalScoreOfCut f c X = hammingWeight X := ite_eq_right px
      rw [exactX]
      omega
  · omega

theorem criticalRankOfCut_mono (f c : (Fin n → Bool) → Bool) (cut : CriticalCut f c) :
    Monotone (criticalRankOfCut f c) := by
  intro X Y ordered
  exact Nat.div_le_div_right (criticalScoreOfCut_mono f c cut ordered)

theorem criticalRankOfCut_lt_of_drop (f c : (Fin n → Bool) → Bool) (cut : CriticalCut f c)
    {X Y : Fin n → Bool} (ordered : X ≤ Y) (one : f X = true) (zero : f Y = false) :
    criticalRankOfCut f c X < criticalRankOfCut f c Y := by
  have follow := criticalScoreOfCut_mono f c cut ordered
  have odd := criticalScoreOfCut_parity f c cut X
  have even := criticalScoreOfCut_parity f c cut Y
  simp only [one, zero, Bool.toNat_true, Bool.toNat_false] at odd even
  unfold criticalRankOfCut
  omega

theorem criticalRankOfCut_lt (f c : (Fin n → Bool) → Bool) (cut : CriticalCut f c)
    (shape : n+1 = 2*M) (X : Fin n → Bool) : criticalRankOfCut f c X < M := by
  let top : Fin n → Bool := fun _ => true
  have topBound : criticalScoreOfCut f c top ≤ n := by
    by_cases parity : OnParity f top
    · simp [criticalScoreOfCut, parity, top, cut.top, hammingWeight]
    · simp [criticalScoreOfCut, parity, top, hammingWeight]
  have toTop := criticalScoreOfCut_mono f c cut (show X ≤ top from fun i => Bool.le_true (X i))
  unfold criticalRankOfCut
  omega

theorem criticalRankOfCut_bounds_nearFischerRank (f c : (Fin n → Bool) → Bool)
    (cut : CriticalCut f c) (bottom : f (fun _ => false) = true) (X : Fin n → Bool) :
    nearFischerRank f X - 1 ≤ criticalRankOfCut f c X ∧
      criticalRankOfCut f c X ≤ nearFischerRank f X := by
  obtain ⟨low, high⟩ := criticalScoreOfCut_bounds f c X
  have parity := criticalScoreOfCut_parity f c cut X
  unfold nearFischerRank nearFischerOffset criticalRankOfCut
  cases fx : f X <;> simp only [bottom, fx, Bool.toNat_true, Bool.toNat_false] at parity ⊢ <;> omega

theorem criticalRankOfCut_le_nearFischerRank (f c : (Fin n → Bool) → Bool)
    (cut : CriticalCut f c) (bottom : f (fun _ => false) = true) (X : Fin n → Bool) :
    criticalRankOfCut f c X ≤ nearFischerRank f X :=
  (criticalRankOfCut_bounds_nearFischerRank f c cut bottom X).2

end PEqualNP.ResolutionCover.SliceComparator
