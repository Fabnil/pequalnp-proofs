import ParityReachInterval
import Mathlib.Data.Fintype.Fin

namespace PEqualNP.ResolutionCover.SliceComparator

abbrev SharpWindowWord (M d : ℕ) := Fin (2*M-1+d) → Bool

variable {M d : ℕ}

def sharpWindowLast (M d : ℕ) (large : 2 ≤ M) : Fin (2*M-1+d) :=
  ⟨2*M-2+d, by omega⟩

/-- Use the complement of the last bit through weight `d+2`, then alternate by weight. -/
def sharpWindowTarget (M d : ℕ) (large : 2 ≤ M) (X : SharpWindowWord M d) : Bool :=
  if hammingWeight X ≤ d+2 then !(X (sharpWindowLast M d large))
  else decide ((hammingWeight X-d-3)%2 = 1)

def sharpWindowScore (M d : ℕ) (large : 2 ≤ M) (X : SharpWindowWord M d) : ℕ :=
  if hammingWeight X ≤ d+2 then 1+(X (sharpWindowLast M d large)).toNat
  else hammingWeight X-d-1

private theorem bool_toNat_le_one (b : Bool) : b.toNat ≤ 1 := by
  cases b <;> decide

theorem sharpWindowScore_mono (large : 2 ≤ M) : Monotone (sharpWindowScore M d large) := by
  intro X Y order
  have weights := hammingWeight_mono order
  by_cases earlyY : hammingWeight Y ≤ d+2
  · have earlyX := weights.trans earlyY
    simp only [sharpWindowScore, ite_eq_left earlyX, ite_eq_left earlyY]
    have bitOrder := Bool.le_iff_imp.mp (order (sharpWindowLast M d large))
    cases hx : X (sharpWindowLast M d large) <;>
      cases hy : Y (sharpWindowLast M d large) <;> simp_all
  · by_cases earlyX : hammingWeight X ≤ d+2
    · simp only [sharpWindowScore, ite_eq_left earlyX, ite_eq_right earlyY]
      have bitBound := bool_toNat_le_one (X (sharpWindowLast M d large))
      omega
    · simp only [sharpWindowScore, ite_eq_right earlyX, ite_eq_right earlyY]
      omega

private theorem decide_parity_toNat (j : ℕ) : (decide (j%2 = 1)).toNat = j%2 := by
  rcases Nat.mod_two_eq_zero_or_one j with even | odd
  · simp [even]
  · simp [odd]

theorem sharpWindowScore_parity (large : 2 ≤ M) (X : SharpWindowWord M d) :
    sharpWindowScore M d large X % 2 = (sharpWindowTarget M d large X).toNat := by
  by_cases early : hammingWeight X ≤ d+2
  · simp only [sharpWindowScore, sharpWindowTarget, ite_eq_left early]
    cases X (sharpWindowLast M d large) <;> decide
  · simp only [sharpWindowScore, sharpWindowTarget, ite_eq_right early, decide_parity_toNat]
    omega

theorem sharpWindowScore_cap (large : 2 ≤ M) (X : SharpWindowWord M d) :
    sharpWindowScore M d large X ≤ 2*M-1 := by
  have weight : hammingWeight X ≤ 2*M-1+d := by
    simpa [hammingWeight] using Finset.card_le_univ
      (Finset.univ.filter fun i : Fin (2*M-1+d) => X i = true)
  by_cases early : hammingWeight X ≤ d+2
  · simp only [sharpWindowScore, ite_eq_left early]
    have bitBound := bool_toNat_le_one (X (sharpWindowLast M d large))
    omega
  · simp only [sharpWindowScore, ite_eq_right early]
    omega

private def sharpPrefix (n j : ℕ) : Fin n → Bool :=
  fun i => decide (i.val < j)

private theorem sharpPrefix_mono (n : ℕ) : Monotone (sharpPrefix n) := by
  intro j k order i
  exact Bool.le_iff_imp.mpr fun on => decide_eq_true ((of_decide_eq_true on).trans_le order)

private theorem sharpPrefix_weight {n j : ℕ} (within : j ≤ n) :
    hammingWeight (sharpPrefix n j) = j := by
  simp only [hammingWeight, sharpPrefix, decide_eq_true_eq, Fin.card_filter_val_lt,
    Nat.min_eq_right within]

private def sharpSingleton (M d : ℕ) (large : 2 ≤ M) : SharpWindowWord M d :=
  fun i => decide (i = sharpWindowLast M d large)

private theorem sharpSingleton_weight (large : 2 ≤ M) :
    hammingWeight (sharpSingleton M d large) = 1 := by
  have support :
      Finset.univ.filter (fun i => sharpSingleton M d large i = true) =
        {sharpWindowLast M d large} := by
    ext i
    simp [sharpSingleton]
  rw [hammingWeight, support, Finset.card_singleton]

private theorem sharpWindowTarget_prefix_toNat (large : 2 ≤ M) {j : ℕ}
    (late : d+2 ≤ j) (within : j ≤ 2*M-1+d) :
    (sharpWindowTarget M d large (sharpPrefix (2*M-1+d) j)).toNat = (j-d-1)%2 := by
  rw [sharpWindowTarget, sharpPrefix_weight within]
  by_cases atStart : j ≤ d+2
  · have off : ¬ (sharpWindowLast M d large).val < j := by
      change ¬ (2*M-2+d < j)
      omega
    rw [ite_eq_left atStart]
    change (!(decide ((sharpWindowLast M d large).val < j))).toNat = _
    rw [decide_eq_false off]
    change 1 = (j-d-1)%2
    omega
  · simp only [ite_eq_right atStart, decide_parity_toNat]
    omega

private theorem sharpWindowScore_at_singleton (large : 2 ≤ M)
    (S : SharpWindowWord M d → ℕ) (mono : Monotone S)
    (parity : ∀ X, S X % 2 = (sharpWindowTarget M d large X).toNat) :
    2 ≤ S (sharpSingleton M d large) := by
  have weightZero : hammingWeight (fun _ : Fin (2*M-1+d) => false) = 0 := by
    simp [hammingWeight]
  have odd : S (fun _ => false) % 2 = 1 := by
    simpa [sharpWindowTarget, weightZero] using parity (fun _ => false)
  have weightEarly : 1 ≤ d+2 := by omega
  have even : S (sharpSingleton M d large) % 2 = 0 := by
    simpa [sharpWindowTarget, sharpSingleton_weight large, weightEarly, sharpSingleton]
      using parity (sharpSingleton M d large)
  have increasing : S (fun _ => false) ≤ S (sharpSingleton M d large) :=
    mono (fun i => Bool.false_le _)
  omega

private theorem sharpWindowScore_at_prefix (large : 2 ≤ M)
    (S : SharpWindowWord M d → ℕ) (mono : Monotone S)
    (parity : ∀ X, S X % 2 = (sharpWindowTarget M d large X).toNat)
    (cap : ∀ X, S X ≤ 2*M-1) :
    S (sharpPrefix (2*M-1+d) (d+2)) ≤ 1 := by
  have along {j : ℕ} (late : d+2 ≤ j) (within : j ≤ 2*M-1+d) :
      S (sharpPrefix (2*M-1+d) j) % 2 = (j-d-1)%2 :=
    (parity _).trans (sharpWindowTarget_prefix_toNat large late within)
  have climb (k : ℕ) (within : d+2+k ≤ 2*M-1+d) :
      S (sharpPrefix (2*M-1+d) (d+2)) + k ≤ S (sharpPrefix (2*M-1+d) (d+2+k)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have first := along (j := d+2+k) (by omega) (by omega)
      have next := along (j := d+2+(k+1)) (by omega) within
      have step := mono (sharpPrefix_mono (2*M-1+d) (show d+2+k ≤ d+2+(k+1) by omega))
      have prior := ih (by omega)
      omega
  have top := cap (sharpPrefix (2*M-1+d) (2*M-1+d))
  have even := along (j := 2*M-1+d) (by omega) le_rfl
  have steps := climb (2*M-3) (by omega)
  have endpoint : d+2+(2*M-3) = 2*M-1+d := by omega
  rw [endpoint] at steps
  omega

/-- At threshold two, every feasible score needs width at least `d+1`. -/
theorem sharpWindow_threshold_width (large : 2 ≤ M) (S : SharpWindowWord M d → ℕ)
    (mono : Monotone S)
    (parity : ∀ X, S X % 2 = (sharpWindowTarget M d large X).toNat)
    (cap : ∀ X, S X ≤ 2*M-1) {q width : ℕ}
    (extension : (fun X => decide (2 ≤ S X)) =
      bandExtension q width (fun X => decide (2 ≤ S X))) :
    d+1 ≤ width := by
  have yes := sharpWindowScore_at_singleton large S mono parity
  have no := sharpWindowScore_at_prefix large S mono parity cap
  have lower : q ≤ 1 := by
    by_contra! tooHigh
    have below : hammingWeight (sharpSingleton M d large) < q := by
      rwa [sharpSingleton_weight large]
    have eq := congrFun extension (sharpSingleton M d large)
    rw [bandExtension_eq_of_below below, decide_eq_true yes] at eq
    contradiction
  have upper : d+2 ≤ q+width := by
    by_contra! tooLow
    have above : q+width < hammingWeight (sharpPrefix (2*M-1+d) (d+2)) := by
      rwa [sharpPrefix_weight (by omega : d+2 ≤ 2*M-1+d)]
    have eq := congrFun extension (sharpPrefix (2*M-1+d) (d+2))
    rw [bandExtension_eq_of_above above, decide_eq_false (by omega)] at eq
    contradiction
  omega

/-- The explicit feasible score achieves the lower width at threshold two. -/
theorem sharpWindowScore_threshold_extension (large : 2 ≤ M) :
    (fun X => decide (2 ≤ sharpWindowScore M d large X)) =
      bandExtension 1 (d+1) (fun X => decide (2 ≤ sharpWindowScore M d large X)) := by
  funext X
  by_cases below : hammingWeight X < 1
  · rw [bandExtension_eq_of_below below]
    let zero : SharpWindowWord M d := fun _ => false
    have equal : zero = X := eq_of_le_of_hammingWeight_eq (fun i => Bool.false_le _)
      (by simpa [hammingWeight, zero] using (show 0 = hammingWeight X by omega))
    rw [← equal]
    simp [sharpWindowScore, zero, hammingWeight]
  · by_cases above : 1+(d+1) < hammingWeight X
    · rw [bandExtension_eq_of_above above]
      simp only [sharpWindowScore, ite_eq_right (by omega : ¬ hammingWeight X ≤ d+2)]
      exact decide_eq_true (by omega)
    · rw [bandExtension_eq_of_inside ⟨by omega, by omega⟩]

end PEqualNP.ResolutionCover.SliceComparator
