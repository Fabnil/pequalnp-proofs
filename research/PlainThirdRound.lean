import TripleRankRound
import PerTargetBridge
import MonotoneFiniteConjunction
import MonotoneFiniteDisjunction

namespace PEqualNP.ResolutionCover.SliceComparator

open scoped BigOperators

variable {n a : ℕ}

private def plainThirdUpper (w : ℕ) : ℕ := w/2+1+w%2

/-- Tripartite rounding without a special score at the bottom of the cube. -/
def plainThirdState (w : ℕ) (j : Fin 3) : ℕ :=
  offsetRoundedScore (w/2) (plainThirdUpper w) j

theorem plainThirdState_mono (j : Fin 3) : Monotone (fun w => plainThirdState w j) := by
  intro u v order
  exact offsetRoundedScore_le j (by omega) (by unfold plainThirdUpper; omega)

theorem plainThirdState_le {w K : ℕ} (room : w ≤ 6*K) (j : Fin 3) :
    plainThirdState w j ≤ 2*K+1 := by
  have shift := j.isLt
  unfold plainThirdState offsetRoundedScore plainThirdUpper
  omega

def plainThirdRound (S : (Fin n → Bool) → ℕ) (j : Fin 3) (X : Fin n → Bool) : Bool :=
  offsetRoundedBit (S X/2) (plainThirdUpper (S X)) j

theorem plainThirdRound_error_count (S : (Fin n → Bool) → ℕ)
    {f : (Fin n → Bool) → Bool} (parity : ∀ X, S X % 2 = (f X).toNat)
    (X : Fin n → Bool) :
    (Finset.univ.filter fun j : Fin 3 => plainThirdRound S j X ≠ f X).card = 1 := by
  let bits (j : Fin 3) := plainThirdRound S j X
  have ones : (Finset.univ.filter (fun j => bits j = true)).card = 1+S X%2 := by
    calc
      _ = ∑ j, (if bits j = true then (1 : ℕ) else 0) := by
        simpa only [Nat.cast_id] using
          (Finset.sum_boole (R:=ℕ) (fun j => bits j = true) Finset.univ).symm
      _ = ∑ j, (bits j).toNat := by
        apply Finset.sum_congr rfl
        intro j _
        cases bits j <;> rfl
      _ = plainThirdUpper (S X) - S X/2 :=
        offsetRoundedBit_count _ _ (by decide) (by unfold plainThirdUpper; omega)
          (by unfold plainThirdUpper; omega)
      _ = 1+S X%2 := by unfold plainThirdUpper; omega
  have partition := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin 3))) (fun j => bits j = true)
  rw [Finset.card_univ,Fintype.card_fin,ones] at partition
  change (Finset.univ.filter (fun j => bits j ≠ f X)).card = 1
  cases bit : f X
  · have even : S X%2 = 0 := by simpa [bit] using parity X
    simpa only [ne_eq,Bool.not_eq_false,even,Nat.add_zero] using ones
  · have odd : S X%2 = 1 := by simpa [bit] using parity X
    change 1+S X%2+(Finset.univ.filter (fun j => bits j ≠ true)).card = 3 at partition
    omega

theorem plainThirdRound_uniform_error (S : (Fin n → Bool) → ℕ)
    {f : (Fin n → Bool) → Bool} (parity : ∀ X, S X % 2 = (f X).toNat)
    (X : Fin n → Bool) :
    (∑ j : Fin 3, if plainThirdRound S j X = f X then 0 else (1/3 : ℝ)) = 1/3 := by
  have mistake (j : Fin 3) :
      (if plainThirdRound S j X = f X then 0 else (1/3 : ℝ)) =
        if plainThirdRound S j X ≠ f X then (1/3 : ℝ) else 0 := by
    by_cases agree : plainThirdRound S j X = f X <;> simp [agree]
  simp_rw [mistake]
  rw [← Finset.sum_filter,Finset.sum_const,plainThirdRound_error_count S parity X]
  simp

theorem negation_compiles_plainThirdRound (K t : ℕ) (limit : K+1 ≤ 2^t)
    (S : (Fin n → Bool) → ℕ) (range : ∀ X, S X ≤ 6*K)
    (thresholds : ∀ k, MonotoneComputes a (fun X => decide (k ≤ S X))) (j : Fin 3) :
    NegationComputes (tripleRankRoundGateBudget K a) t (plainThirdRound S j) := by
  classical
  let H (w : ℕ) := plainThirdState w j
  have mono : Monotone H := plainThirdState_mono j
  have parity (X : Fin n → Bool) : H (S X)%2 = (plainThirdRound S j X).toNat := by
    change H (S X)%2 = (decide (H (S X)%2 = 1)).toNat
    rcases Nat.mod_two_eq_zero_or_one (H (S X)) with even | odd
    · simp [even]
    · simp [odd]
  have small (X : Fin n → Bool) : H (S X) < 2*(K+1) := by
    have cap : H (S X) ≤ 2*K+1 := plainThirdState_le (range X) j
    omega
  have newThresholds (k : ℕ) : MonotoneComputes a (fun X => decide (k ≤ H (S X))) := by
    by_cases reached : ∃ w, k ≤ H w
    · apply (thresholds (Nat.find reached)).congr
      intro X
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      exact ⟨fun ordered => (Nat.find_spec reached).trans (mono ordered),
        fun hit => Nat.find_min' reached hit⟩
    · apply (thresholds (6*K+1)).congr
      intro X
      have below : ¬ 6*K+1 ≤ S X := by have := range X; omega
      have noHit : ¬ k ≤ H (S X) := fun hit => reached ⟨S X,hit⟩
      simp [below,noHit]
  have compiled := negation_compiles_of_score_thresholds (M:=K+1) (H ∘ S) parity small
    (by omega) limit (fun k _ _ => newThresholds k)
  simpa [tripleRankRoundGateBudget] using compiled

open PEqualNP.CircuitLowerBounds (Circuit)
open PEqualNP.MetaComplexity (FanInTwo Monotone2)
open PEqualNP.Outside.L_meta_61135.Compiler (input)
open MinPlus (MonotoneDecides monotone_decides_count_ge monotone_decides_exists
  monotone_decides_forall)

variable {c : ℕ}

/-- Extend a score by a Hamming clock and one initial unit. -/
def clockedScore (S : (Fin n → Bool) → ℕ) (X : Fin (n+c) → Bool) : ℕ :=
  1+hammingWeight (fun i : Fin c => X (i.natAdd n))+S (fun i : Fin n => X (i.castAdd c))

def clockedScoreThresholdBudget (c a : ℕ) : ℕ :=
  (c+1)*(2*(a+c*(c-1)+1)+1)

private theorem decides_congr {m g : ℕ} {P Q : (Fin m → Bool) → Prop}
    (fits : MonotoneDecides g P) (equiv : ∀ X, P X ↔ Q X) : MonotoneDecides g Q := by
  obtain ⟨C,fit,mono,value⟩ := fits
  exact ⟨C,fit,mono,fun X => (value X).trans (equiv X)⟩

private theorem decides_mono {m g h : ℕ} {P : (Fin m → Bool) → Prop}
    (fits : MonotoneDecides g P) (cap : g ≤ h) : MonotoneDecides h P := by
  obtain ⟨C,fit,mono,value⟩ := fits
  exact ⟨C,⟨fit.1,fit.2.1,fit.2.2.1,fit.2.2.2.trans cap⟩,mono,value⟩

private theorem decides_var {m : ℕ} (i : Fin m) :
    MonotoneDecides 0 (fun X : Fin m → Bool => X i = true) := by
  let C : Circuit := ⟨[],i.val⟩
  refine ⟨C,⟨by simp [C,FanInTwo],by simp [C,PEqualNP.MetaComplexity.NestedCover.ReadsBack],
    ?_,by simp [C,Circuit.size]⟩,by simp [C,Monotone2],?_⟩
  · have := i.isLt
    change i.val < m+2+0
    omega
  · intro X
    change (input X).getD i.val false = true ↔ X i = true
    rw [input,List.getD_append _ _ _ _ (by simp)]
    simp

private theorem decides_and {m g : ℕ} {P Q : (Fin m → Bool) → Prop}
    (left : MonotoneDecides g P) (right : MonotoneDecides g Q) :
    MonotoneDecides (2*(g+1)) (fun X => P X ∧ Q X) := by
  classical
  let test (i : Fin 2) (X : Fin m → Bool) := if i = 0 then P X else Q X
  have each (i : Fin 2) : MonotoneDecides g (test i) := by
    fin_cases i
    · exact decides_congr left (fun X => by simp [test])
    · exact decides_congr right (fun X => by simp [test])
  have built := monotone_decides_forall test each
  rw [Fintype.card_fin] at built
  apply decides_congr built
  intro X
  constructor
  · exact fun yes => ⟨by simpa [test] using yes 0,by simpa [test] using yes 1⟩
  · rintro ⟨yes,no⟩ i
    fin_cases i <;> simp [test,yes,no]

/-- Threshold the sum by disjoining all possible contributions from the clock. -/
theorem monotone_compiles_clockedScore (S : (Fin n → Bool) → ℕ)
    (thresholds : ∀ k, MonotoneComputes a (fun X => decide (k ≤ S X))) (k : ℕ) :
    MonotoneComputes (clockedScoreThresholdBudget c a)
      (fun X : Fin (n+c) → Bool => decide (k ≤ clockedScore S X)) := by
  let clock (X : Fin (n+c) → Bool) : ℕ := hammingWeight (fun i : Fin c => X (i.natAdd n))
  let ports (i : Fin n) : Bool ⊕ Fin (n+c) := .inr (i.castAdd c)
  let base (X : Fin (n+c) → Bool) : ℕ := S (rankProbePivot ports X)
  let test (i : Fin (c+1)) (X : Fin (n+c) → Bool) : Prop :=
    i.val ≤ clock X ∧ k-1-i.val ≤ base X
  have clockTest (j : ℕ) : MonotoneDecides (c*(c-1)) (fun X => j ≤ clock X) := by
    simpa only [clock,hammingWeight,Nat.mul_zero,Nat.zero_add] using
      monotone_decides_count_ge
        (fun (i : Fin c) (X : Fin (n+c) → Bool) => X (i.natAdd n))
        (fun i => decides_var (i.natAdd n)) j
  have baseTest (j : ℕ) : MonotoneDecides a (fun X => j ≤ base X) := by
    have compiled := (thresholds j).rankProbe ports
    exact decides_congr compiled (fun X => by simp only [base,decide_eq_true_eq])
  have each (i : Fin (c+1)) : MonotoneDecides (2*(a+c*(c-1)+1)) (test i) :=
    decides_and (decides_mono (clockTest i.val) (Nat.le_add_left _ _))
      (decides_mono (baseTest (k-1-i.val)) (Nat.le_add_right _ _))
  have combined := monotone_decides_exists test each
  rw [Fintype.card_fin] at combined
  apply decides_congr combined
  intro X
  rw [decide_eq_true_eq]
  change (∃ i : Fin (c+1), i.val ≤ clock X ∧ k-1-i.val ≤ base X) ↔
    k ≤ 1+clock X+base X
  constructor
  · rintro ⟨i,first,second⟩
    omega
  · intro enough
    have cap : clock X ≤ c := (Finset.card_filter_le _ _).trans_eq (by simp)
    refine ⟨⟨clock X,by omega⟩,Nat.le_refl _,?_⟩
    change k-1-clock X ≤ base X
    omega

end PEqualNP.ResolutionCover.SliceComparator
