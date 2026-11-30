import PointwiseScoreTransfer
import Mathlib.Algebra.Order.Floor.BigOperators

namespace PEqualNP.ResolutionCover.SliceComparator

open scoped BigOperators

variable {n M a r s Q : ℕ}

/-- Discrete Hermite identity for the shifts of a natural division. -/
theorem sum_fin_add_div (v : ℕ) (positive : 0 < Q) :
    (∑ j : Fin Q, (v+j.val)/Q) = v := by
  have count := Int.sum_range_add_ediv (v : ℤ) positive
  rw [Finset.sum_range] at count
  exact_mod_cast count

def offsetRoundedScore (A B : ℕ) (j : Fin Q) : ℕ :=
  (A+j.val)/Q+(B+j.val)/Q

def offsetRoundedBit (A B : ℕ) (j : Fin Q) : Bool :=
  decide (offsetRoundedScore A B j % 2 = 1)

theorem offsetRoundedScore_le {A B A' B' : ℕ} (j : Fin Q) (lower : A ≤ A') (upper : B ≤ B') :
    offsetRoundedScore A B j ≤ offsetRoundedScore A' B' j :=
  Nat.add_le_add (Nat.div_le_div_right (Nat.add_le_add_right lower _))
    (Nat.div_le_div_right (Nat.add_le_add_right upper _))

theorem offsetRoundedScore_lt_four {A B : ℕ} (j : Fin Q) (cap : A ≤ Q) (width : B ≤ A+Q) :
    offsetRoundedScore A B j < 4 := by
  have positive : 0 < Q := Nat.zero_lt_of_lt j.isLt
  have left : (A+j.val)/Q < 2 := (Nat.div_lt_iff_lt_mul positive).mpr (by omega)
  have right : (B+j.val)/Q < 3 := (Nat.div_lt_iff_lt_mul positive).mpr (by omega)
  unfold offsetRoundedScore
  omega

theorem offsetRoundedBit_count (A B : ℕ) (positive : 0 < Q)
    (ordered : A ≤ B) (width : B ≤ A+Q) :
    (∑ j : Fin Q, (offsetRoundedBit A B j).toNat) = B-A := by
  have lower (j : Fin Q) : (A+j.val)/Q ≤ (B+j.val)/Q :=
    Nat.div_le_div_right (Nat.add_le_add_right ordered _)
  have bit (j : Fin Q) : (offsetRoundedBit A B j).toNat = (B+j.val)/Q-(A+j.val)/Q := by
    have upper : (B+j.val)/Q ≤ (A+j.val)/Q+1 := by
      rw [← Nat.add_div_right (A+j.val) positive]
      exact Nat.div_le_div_right (by omega)
    have low := lower j
    have parity : ((A+j.val)/Q+(B+j.val)/Q)%2 = (B+j.val)/Q-(A+j.val)/Q := by omega
    unfold offsetRoundedBit offsetRoundedScore
    rw [parity]
    by_cases equal : (B+j.val)/Q-(A+j.val)/Q = 1
    · simp [equal]
    · have zero : (B+j.val)/Q-(A+j.val)/Q = 0 := by omega
      simp [zero]
  simp_rw [bit]
  rw [Finset.sum_tsub_distrib _ (fun j _ => lower j),sum_fin_add_div _ positive,
    sum_fin_add_div _ positive]

/-- Shift the probe rank above the lowest score and improve that score's bit probability. -/
def endpointRoundLower (base w : ℕ) : ℕ :=
  2*(w/2)+(if base < w then 2 else 0)

def endpointRoundOnes (M base w : ℕ) : ℕ :=
  M-1+2*(w%2)+(if w = base then 2 else 0)

def endpointRoundUpper (M base w : ℕ) : ℕ :=
  endpointRoundLower base w+endpointRoundOnes M base w

theorem endpointRoundLower_mono (base : ℕ) : Monotone (endpointRoundLower base) := by
  intro u v ordered
  have halves : u/2 ≤ v/2 := Nat.div_le_div_right ordered
  unfold endpointRoundLower
  split_ifs <;> omega

theorem endpointRoundUpper_eq (M base w : ℕ) :
    endpointRoundUpper M base w = w+w%2+(M-1)+(if base ≤ w then 2 else 0) := by
  unfold endpointRoundUpper endpointRoundLower endpointRoundOnes
  have digits := Nat.mod_add_div w 2
  split_ifs <;> omega

theorem endpointRoundUpper_mono (M base : ℕ) : Monotone (endpointRoundUpper M base) := by
  intro u v ordered
  have evenStep : u+u%2 ≤ v+v%2 := by
    rcases lt_or_eq_of_le ordered with earlier | same
    · omega
    · subst v
      rfl
  rw [endpointRoundUpper_eq,endpointRoundUpper_eq]
  split_ifs <;> omega

theorem endpointRoundLower_le {base w : ℕ} (range : w ≤ 2*M-1) :
    endpointRoundLower base w ≤ 2*M := by
  unfold endpointRoundLower
  split_ifs <;> omega

theorem endpointRoundOnes_le (large : 3 ≤ M) (base w : ℕ) :
    endpointRoundOnes M base w ≤ 2*M := by
  unfold endpointRoundOnes
  split_ifs <;> omega

def endpointRoundApprox (M : ℕ) (S : (Fin n → Bool) → ℕ) (j : Fin (2*M))
    (X : Fin n → Bool) : Bool :=
  offsetRoundedBit (endpointRoundLower (S (fun _ => false)) (S X))
    (endpointRoundUpper M (S (fun _ => false)) (S X)) j

private theorem monotone_comparison_of_monotone_score_map (S : (Fin n → Bool) → ℕ)
    (H : ℕ → ℕ) (mono : Monotone H)
    (thresholds : ∀ k, MonotoneComputes a (fun X => decide (k ≤ S X))) (k : ℕ) :
    MonotoneComputes a (fun X => decide (k ≤ H (S X))) := by
  classical
  by_cases reached : ∃ w, k ≤ H w
  · apply (thresholds (Nat.find reached)).congr
    intro X
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact ⟨fun ordered => (Nat.find_spec reached).trans (mono ordered),
      fun hit => Nat.find_min' reached hit⟩
  · apply ((NotTranscript.monotone_const (n := n) false).mono (Nat.zero_le a)).congr
    intro X
    simp [show ¬ k ≤ H (S X) from fun h => reached ⟨S X,h⟩]

theorem endpoint_round_score_compiles (S : (Fin n → Bool) → ℕ) (large : 3 ≤ M)
    (range : ∀ X, S X ≤ 2*M-1)
    (thresholds : ∀ k, MonotoneComputes a (fun X => decide (k ≤ S X))) (j : Fin (2*M)) :
    NegationComputes (3*a+8) 1 (endpointRoundApprox M S j) := by
  let base := S (fun _ => false)
  let H (w : ℕ) := offsetRoundedScore (endpointRoundLower base w) (endpointRoundUpper M base w) j
  have mono : Monotone H := fun _ _ order =>
    offsetRoundedScore_le j (endpointRoundLower_mono base order) (endpointRoundUpper_mono M base order)
  have parity (X : Fin n → Bool) : H (S X) % 2 = (endpointRoundApprox M S j X).toNat := by
    change H (S X) % 2 = (decide (H (S X) % 2 = 1)).toNat
    rcases Nat.mod_two_eq_zero_or_one (H (S X)) with zero | one
    · simp [zero]
    · simp [one]
  have small (X : Fin n → Bool) : H (S X) < 2*2 :=
    offsetRoundedScore_lt_four j (endpointRoundLower_le (range X))
      (Nat.add_le_add_left (endpointRoundOnes_le large _ _) _)
  have compiled := negation_compiles_of_score_thresholds (M := 2) (r := 1) (H ∘ S) parity small
    (by omega) (by norm_num) (fun k _ _ =>
      monotone_comparison_of_monotone_score_map S H mono thresholds k)
  exact compiled.mono (by omega)

theorem endpoint_round_error_count (S : (Fin n → Bool) → ℕ) (large : 3 ≤ M)
    {f : (Fin n → Bool) → Bool} (parity : ∀ X, S X % 2 = (f X).toNat)
    (bottomOdd : S (fun _ => false) % 2 = 1) (X : Fin n → Bool) :
    (Finset.univ.filter (fun j : Fin (2*M) => endpointRoundApprox M S j X ≠ f X)).card =
      M-1-(if S X = S (fun _ => false) then 2 else 0) := by
  let base := S (fun _ => false)
  let A := endpointRoundLower base (S X)
  let P := endpointRoundOnes M base (S X)
  let bits (j : Fin (2*M)) := endpointRoundApprox M S j X
  have ones : (Finset.univ.filter (fun j => bits j = true)).card = P := by
    calc
      _ = ∑ j, if bits j = true then (1 : ℕ) else 0 := by
        simpa only [Nat.cast_id] using (Finset.sum_boole (R := ℕ) (fun j => bits j = true) Finset.univ).symm
      _ = ∑ j, (bits j).toNat := by
        apply Finset.sum_congr rfl
        intro j _
        cases bits j <;> rfl
      _ = (A+P)-A := offsetRoundedBit_count A (A+P) (by omega)
        (Nat.le_add_right _ _) (Nat.add_le_add_left (endpointRoundOnes_le large _ _) _)
      _ = P := by omega
  have partition := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (2*M)))) (fun j => bits j = true)
  rw [Finset.card_univ,Fintype.card_fin,ones] at partition
  change (Finset.univ.filter (fun j => bits j ≠ f X)).card =
    M-1-(if S X = base then 2 else 0)
  cases output : f X
  · have even : S X % 2 = 0 := by simpa [output] using parity X
    have different : S X ≠ base := by
      intro eq
      rw [eq] at even
      change base % 2 = 1 at bottomOdd
      omega
    have size : P = M-1 := by simp [P,endpointRoundOnes,even,different]
    simpa only [ne_eq,Bool.not_eq_false,different,ite_false,Nat.sub_zero,size] using ones
  · have odd : S X % 2 = 1 := by simpa [output] using parity X
    change P + (Finset.univ.filter (fun j => bits j ≠ true)).card = 2*M at partition
    dsimp only [P,endpointRoundOnes] at partition
    rw [odd] at partition
    split_ifs at partition ⊢ <;> omega

noncomputable def endpointRoundMass (M : ℕ) : ℝ := 1/(2*(M : ℝ))

noncomputable def endpointRoundBoundaryError (M : ℕ) : ℝ := ((M : ℝ)-1)/(2*(M : ℝ))

theorem endpointRoundMass_nonneg (M : ℕ) : 0 ≤ endpointRoundMass M := by
  unfold endpointRoundMass
  positivity

theorem endpointRoundMass_total {M : ℕ} (positive : 0 < M) :
    (∑ _ : Fin (2*M), endpointRoundMass M) = 1 := by
  have denominator : 0 < (2 : ℝ)*(M : ℝ) := by positivity
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,endpointRoundMass]
  simp only [Nat.cast_mul,Nat.cast_ofNat]
  rw [mul_one_div,div_self (ne_of_gt denominator)]

theorem endpoint_round_error_exact (S : (Fin n → Bool) → ℕ) (large : 3 ≤ M)
    {f : (Fin n → Bool) → Bool} (parity : ∀ X, S X % 2 = (f X).toNat)
    (bottomOdd : S (fun _ => false) % 2 = 1) (X : Fin n → Bool) :
    (∑ j : Fin (2*M), if endpointRoundApprox M S j X = f X then 0 else endpointRoundMass M) =
      endpointRoundBoundaryError M-(if S X = S (fun _ => false) then 1/(M : ℝ) else 0) := by
  let wrong := Finset.univ.filter (fun j : Fin (2*M) => endpointRoundApprox M S j X ≠ f X)
  have probability :
      (∑ j : Fin (2*M), if endpointRoundApprox M S j X = f X then 0 else endpointRoundMass M) =
        (wrong.card : ℝ)*endpointRoundMass M := calc
    _ = ∑ _ ∈ wrong, endpointRoundMass M := by
      rw [show wrong = Finset.univ.filter _ from rfl,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      by_cases equal : endpointRoundApprox M S j X = f X <;> simp [equal]
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]
  have card : wrong.card = M-1-(if S X = S (fun _ => false) then 2 else 0) :=
    endpoint_round_error_count S large parity bottomOdd X
  rw [probability,card,endpointRoundMass,endpointRoundBoundaryError]
  by_cases atBottom : S X = S (fun _ => false)
  · have realPositive : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
    simp only [atBottom,ite_true,Nat.cast_sub (by omega : 2 ≤ M-1),
      Nat.cast_sub (by omega : 1 ≤ M),Nat.cast_ofNat,Nat.cast_one]
    field_simp [ne_of_gt realPositive]
  · simp only [atBottom,ite_false,sub_zero,Nat.sub_zero,
      Nat.cast_sub (by omega : 1 ≤ M),Nat.cast_one]
    ring

/-- Compile a critical exact circuit into one-NOT samples with a strictly
better error at the all-false input when its target bit is one. -/
theorem endpoint_round_from_exact {f : (Fin n → Bool) → Bool}
    (compiled : NegationComputes s r f) (large : 3 ≤ 2^r) (bottom : f (fun _ => false) = true) :
    let M := 2^r
    ∃ F : Fin (2*M) → (Fin n → Bool) → Bool,
      (∀ j, NegationComputes (3*(s+r)+8) 1 (F j)) ∧
      (∀ X, (∑ j, if F j X = f X then 0 else endpointRoundMass M) ≤ endpointRoundBoundaryError M) ∧
      (∑ j, if F j (fun _ => false) = f (fun _ => false) then 0 else endpointRoundMass M) =
        endpointRoundBoundaryError M-1/(M : ℝ) := by
  let M := 2^r
  obtain ⟨R,_,_,room,tests,guards⟩ := monotone_rank_guards_of_negationComputes compiled
  have cap (X : Fin n → Bool) : R X ≤ M-1 := by have := room X; dsimp [M]; omega
  obtain ⟨_,range,parity,thresholds⟩ := monotone_parity_score_of_rank_guards R cap tests guards
  let S := parityScoreOfRank R f
  have tight (X : Fin n → Bool) : S X ≤ 2*M-1 := by
    change parityScoreOfRank R f X ≤ 2*M-1
    have upper := range X
    omega
  have bottomOdd : S (fun _ => false) % 2 = 1 := by simpa [bottom] using parity (fun _ => false)
  refine ⟨endpointRoundApprox M S, endpoint_round_score_compiles S large tight thresholds, ?_,?_⟩
  · intro X
    rw [endpoint_round_error_exact S large parity bottomOdd X]
    exact sub_le_self _ (by split <;> positivity)
  · rw [endpoint_round_error_exact S large parity bottomOdd (fun _ => false)]
    simp

end PEqualNP.ResolutionCover.SliceComparator
