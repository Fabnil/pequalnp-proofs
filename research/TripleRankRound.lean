import EndpointWeightedRound

namespace PEqualNP.ResolutionCover.SliceComparator

open scoped BigOperators

variable {n K a t : ℕ}

/-- At the minimum score, one extra positive bit is available without
raising either rounded rank threshold. -/
def tripleRankLower (base w : ℕ) : ℕ :=
  w/2+(if base < w then 1 else 0)

private def tripleRankOnes (base w : ℕ) : ℕ :=
  1+w%2+(if w = base then 1 else 0)

def tripleRankUpper (base w : ℕ) : ℕ :=
  tripleRankLower base w+tripleRankOnes base w

theorem tripleRankLower_mono (base : ℕ) : Monotone (tripleRankLower base) := by
  intro u v order
  unfold tripleRankLower
  split_ifs <;> omega

theorem tripleRankUpper_eq (base w : ℕ) :
    tripleRankUpper base w = (w+1)/2+1+(if base ≤ w then 1 else 0) := by
  unfold tripleRankUpper tripleRankLower tripleRankOnes
  split_ifs <;> omega

theorem tripleRankUpper_mono (base : ℕ) : Monotone (tripleRankUpper base) := by
  intro u v order
  rw [tripleRankUpper_eq,tripleRankUpper_eq]
  split_ifs <;> omega

def tripleRankState (base w : ℕ) (j : Fin 3) : ℕ :=
  offsetRoundedScore (tripleRankLower base w) (tripleRankUpper base w) j

theorem tripleRankState_mono (base : ℕ) (j : Fin 3) :
    Monotone (fun w => tripleRankState base w j) :=
  fun _ _ order => offsetRoundedScore_le j (tripleRankLower_mono base order)
    (tripleRankUpper_mono base order)

private theorem tripleRankOnes_le (base w : ℕ) : tripleRankOnes base w ≤ 3 := by
  unfold tripleRankOnes
  split_ifs <;> omega

theorem tripleRankState_le {w : ℕ} (positive : 0 < K) (room : w ≤ 6*K-1)
    (base : ℕ) (j : Fin 3) : tripleRankState base w j ≤ 2*K+1 := by
  have lower : tripleRankLower base w ≤ 3*K := by
    unfold tripleRankLower
    split_ifs <;> omega
  have upper : tripleRankUpper base w ≤ 3*K+3 := by
    have := tripleRankOnes_le base w
    unfold tripleRankUpper
    omega
  have jBound := j.isLt
  unfold tripleRankState offsetRoundedScore
  omega

def tripleRankRound (S : (Fin n → Bool) → ℕ) (j : Fin 3) (X : Fin n → Bool) : Bool :=
  offsetRoundedBit (tripleRankLower (S fun _ => false) (S X))
    (tripleRankUpper (S fun _ => false) (S X)) j

theorem tripleRankRound_error_count (S : (Fin n → Bool) → ℕ)
    {f : (Fin n → Bool) → Bool} (parity : ∀ X, S X % 2 = (f X).toNat)
    (bottomOdd : S (fun _ => false)%2 = 1) (X : Fin n → Bool) :
    (Finset.univ.filter fun j : Fin 3 => tripleRankRound S j X ≠ f X).card =
      if S X = S (fun _ => false) then 0 else 1 := by
  let base := S (fun _ => false)
  let A := tripleRankLower base (S X)
  let P := tripleRankOnes base (S X)
  let bits (j : Fin 3) := tripleRankRound S j X
  have ones : (Finset.univ.filter (fun j => bits j = true)).card = P := by
    calc
      _ = ∑ j, if bits j = true then (1 : ℕ) else 0 := by
        simpa only [Nat.cast_id] using
          (Finset.sum_boole (R:=ℕ) (fun j => bits j = true) Finset.univ).symm
      _ = ∑ j, (bits j).toNat := by
        apply Finset.sum_congr rfl
        intro j _
        cases bits j <;> rfl
      _ = (A+P)-A := offsetRoundedBit_count A (A+P) (by decide)
        (Nat.le_add_right _ _) (Nat.add_le_add_left (tripleRankOnes_le _ _) _)
      _ = P := by omega
  have partition := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin 3))) (fun j => bits j = true)
  rw [Finset.card_univ,Fintype.card_fin,ones] at partition
  change (Finset.univ.filter (fun j => bits j ≠ f X)).card = if S X = base then 0 else 1
  cases output : f X
  · have even : S X%2 = 0 := by simpa [output] using parity X
    have different : S X ≠ base := by
      intro eq
      rw [eq] at even
      change base%2 = 1 at bottomOdd
      omega
    have size : P = 1 := by simp [P,tripleRankOnes,even,different]
    simpa only [ne_eq,Bool.not_eq_false,different,ite_false,size] using ones
  · have odd : S X%2 = 1 := by simpa [output] using parity X
    change P+(Finset.univ.filter (fun j => bits j ≠ true)).card = 3 at partition
    dsimp only [P,tripleRankOnes] at partition
    rw [odd] at partition
    split_ifs at partition ⊢ <;> omega

theorem tripleRankRound_uniform_error (S : (Fin n → Bool) → ℕ)
    {f : (Fin n → Bool) → Bool} (parity : ∀ X, S X%2 = (f X).toNat)
    (bottomOdd : S (fun _ => false)%2 = 1) (X : Fin n → Bool) :
    (∑ j : Fin 3, if tripleRankRound S j X = f X then 0 else (1/3 : ℝ)) =
      if S X = S (fun _ => false) then 0 else (1/3 : ℝ) := by
  have mistake (j : Fin 3) :
      (if tripleRankRound S j X = f X then 0 else (1/3 : ℝ)) =
        if tripleRankRound S j X ≠ f X then (1/3 : ℝ) else 0 := by
    by_cases agree : tripleRankRound S j X = f X <;> simp [agree]
  simp_rw [mistake]
  rw [← Finset.sum_filter,Finset.sum_const,tripleRankRound_error_count S parity bottomOdd X]
  split_ifs <;> simp

def tripleRankRoundGateBudget (K a : ℕ) : ℕ :=
  K*a+(K+1)*a+4*K+2*(K+1)

theorem negation_compiles_tripleRankRound (K t : ℕ) (positive : 0 < K)
    (limit : K+1 ≤ 2^t) (S : (Fin n → Bool) → ℕ) (range : ∀ X, S X ≤ 6*K-1)
    (thresholds : ∀ k, MonotoneComputes a (fun X => decide (k ≤ S X))) (j : Fin 3) :
    NegationComputes (tripleRankRoundGateBudget K a) t (tripleRankRound S j) := by
  classical
  let base := S (fun _ => false)
  let H (w : ℕ) := tripleRankState base w j
  have mono : Monotone H := tripleRankState_mono base j
  have parity (X : Fin n → Bool) : H (S X)%2 = (tripleRankRound S j X).toNat := by
    change H (S X)%2 = (decide (H (S X)%2 = 1)).toNat
    rcases Nat.mod_two_eq_zero_or_one (H (S X)) with even | odd
    · simp [even]
    · simp [odd]
  have small (X : Fin n → Bool) : H (S X) < 2*(K+1) := by
    have := tripleRankState_le positive (range X) base j
    change H (S X) ≤ 2*K+1 at this
    omega
  have newThresholds (k : ℕ) : MonotoneComputes a (fun X => decide (k ≤ H (S X))) := by
    by_cases reached : ∃ w, k ≤ H w
    · apply (thresholds (Nat.find reached)).congr
      intro X
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      exact ⟨fun ordered => (Nat.find_spec reached).trans (mono ordered),
        fun hit => Nat.find_min' reached hit⟩
    · apply (thresholds (6*K)).congr
      intro X
      have below : ¬ 6*K ≤ S X := by have := range X; omega
      have noHit : ¬ k ≤ H (S X) := fun hit => reached ⟨S X,hit⟩
      simp [below,noHit]
  have compiled := negation_compiles_of_score_thresholds (M:=K+1) (H ∘ S) parity small
    (by omega) limit (fun k _ _ => newThresholds k)
  simpa [tripleRankRoundGateBudget] using compiled

end PEqualNP.ResolutionCover.SliceComparator
