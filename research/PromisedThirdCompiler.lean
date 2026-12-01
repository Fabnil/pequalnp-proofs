import PromisedWindowScore
import PromisedThirdLower
import TripleRankRound
import LocalScoreWindow
import PerTargetRankOptimal

namespace PEqualNP.ResolutionCover.SliceComparator

open PEqualNP.Outside.L_lib_823 (Cb)
open scoped BigOperators

variable {n d K t g a : ℕ} {P : (Fin n → Bool) → Prop} {f : (Fin n → Bool) → Bool}

/-- A uniform triple with error at most one third on the promise and
zero error at the all-false word. -/
def PromisedThirdTriple (P : (Fin n → Bool) → Prop) (f : (Fin n → Bool) → Bool) (s t : ℕ) : Prop :=
  ∃ F : Fin 3 → (Fin n → Bool) → Bool,
    (∀ j, NegationComputes s t (F j)) ∧
    (∀ X, P X → endpointError f F (fun _ => (1/3 : ℝ)) X ≤ 1/3) ∧
    endpointError f F (fun _ => (1/3 : ℝ)) (fun _ => false) = 0

/-- A bounded score only needs to match the target parity on the promise. -/
theorem promisedThirdTriple_of_score (positive : 0 < K) (limit : K+1 ≤ 2^t)
    (S : (Fin n → Bool) → ℕ) (range : ∀ X, S X ≤ 6*K-1)
    (parity : ∀ X, P X → S X%2 = (f X).toNat)
    (bottomLegal : P (fun _ => false)) (bottomOdd : S (fun _ => false)%2=1)
    (tests : ∀ k, MonotoneComputes a (fun X => decide (k ≤ S X))) :
    PromisedThirdTriple P f (tripleRankRoundGateBudget K a) t := by
  let completed (X : Fin n → Bool) := decide (S X%2=1)
  have parityAll (X : Fin n → Bool) : S X%2 = (completed X).toNat := by
    rcases Nat.mod_two_eq_zero_or_one (S X) with even | odd
    · simp [completed,even]
    · simp [completed,odd]
  have agrees (X : Fin n → Bool) (legal : P X) : completed X = f X := by
    unfold completed
    rw [parity X legal]
    cases f X <;> decide
  have endpoint (X : Fin n → Bool) (legal : P X) :
      endpointError f (tripleRankRound S) (fun _ => (1/3 : ℝ)) X =
        if S X = S (fun _ => false) then 0 else (1/3 : ℝ) := by
    unfold endpointError
    rw [← agrees X legal]
    exact tripleRankRound_uniform_error S parityAll bottomOdd X
  refine ⟨tripleRankRound S,negation_compiles_tripleRankRound K t positive limit S range tests,?_,?_⟩
  · intro X legal
    rw [endpoint X legal]
    split <;> norm_num
  · rw [endpoint _ bottomLegal,ite_eq_left rfl]

def promisedThirdWindowBudget (n d K g : ℕ) : ℕ :=
  tripleRankRoundGateBudget K (bandGateBudget n (d+1) g)

/-- At arity at most 6K−1+d, ordinary tests for the bounded path
score suffice. The compilation expands a weight band of width d+1. -/
theorem promisedThirdTriple_of_ordinary_window_thresholds (positive : 0 < K) (limit : K+1 ≤ 2^t)
    (shape : n ≤ 6*K-1+d)
    (drops : ∀ q, Nonempty (PromisedDrops P f q (fun _ => true)) → q<3*K)
    (bottomLegal : P (fun _ => false)) (bottomTrue : f (fun _ => false) = true)
    (thresholds : ∀ k, Cb (Fin n) g (fun X => decide (k ≤ promisedWindowScore P f d (3*K) X))) :
    PromisedThirdTriple P f (promisedThirdWindowBudget n d K g) t := by
  let S := promisedWindowScore P f d (3*K)
  have shape' : n ≤ 2*(3*K)-1+d := by omega
  have range (X : Fin n → Bool) : S X ≤ 6*K-1 := by
    have bound := promisedWindowScore_capacity (P:=P) (f:=f) (M:=3*K) (X:=X) shape'
    change S X ≤ _ at bound
    omega
  have parity (X : Fin n → Bool) (legal : P X) : S X%2=(f X).toNat :=
    promisedWindowScore_parity shape' drops legal
  have bottomOdd : S (fun _ => false)%2=1 := by
    have bit := parity (fun _ => false) bottomLegal
    simpa only [bottomTrue,Bool.toNat_true] using bit
  have tests (k : ℕ) : MonotoneComputes (bandGateBudget n (d+1) g) (fun X => decide (k ≤ S X)) := by
    have lower (X : Fin n → Bool) : hammingWeight X-(d+1) ≤ S X := by
      simpa only [Nat.sub_sub] using promisedWindowScore_weight_lower P f d (3*K) X
    have upper := promisedWindowScore_weight_upper P f d (3*K)
    have compiled := monotone_score_threshold_of_window_sharp S (promisedWindowScore_mono P f d (3*K))
      lower upper k (thresholds k)
    simpa only [show 1+(d+1)-1=d+1 by omega] using compiled
  exact promisedThirdTriple_of_score positive limit S range parity bottomLegal bottomOdd tests

/-- At unrestricted size, the ordered-drop count characterizes
feasibility for the one-third profile with a correct bottom bit. -/
theorem promisedThirdTriple_iff_drop_bound (nonzero : 0 < t)
    (bottomLegal : P (fun _ => false)) (bottomTrue : f (fun _ => false) = true) :
    (∃ s, PromisedThirdTriple P f s t) ↔
      ∀ q, Nonempty (PromisedDrops P f q (fun _ => true)) → q<3*(2^t-1) := by
  let K := 2^t-1
  have power : (2 : ℕ)^1 ≤ 2^t := Nat.pow_le_pow_right (by decide) nonzero
  have positive : 0 < K := by omega
  constructor
  · rintro ⟨s,F,compiled,error,perfect⟩ q existsChain
    obtain ⟨D⟩ := existsChain
    have total : (∑ _ : Fin 3, (1/3 : ℝ)) = 1 := by norm_num [Finset.sum_const,nsmul_eq_mul]
    have bound := promised_drop_count_le_of_third bottomLegal bottomTrue D.left D.right D.up D.before
      (fun _ _ order => D.ordered order) D.legalLeft D.legalRight D.left_true D.right_false F compiled
      (fun _ => (1/3 : ℝ)) (by intro; positivity) total error perfect
    omega
  · intro drops
    have shape : n ≤ 2*(3*K)-1+n := by omega
    let S := promisedWindowScore P f n (3*K)
    have range (X : Fin n → Bool) : S X ≤ 6*K-1 := by
      have bound := promisedWindowScore_capacity (P:=P) (f:=f) (M:=3*K) (X:=X) shape
      change S X ≤ _ at bound
      omega
    have parity (X : Fin n → Bool) (legal : P X) : S X%2=(f X).toNat :=
      promisedWindowScore_parity shape drops legal
    have bottomOdd : S (fun _ => false)%2=1 := by
      simpa only [bottomTrue,Bool.toNat_true] using parity _ bottomLegal
    have tests (k : ℕ) : MonotoneComputes (monotoneTruthTableBudget n) (fun X => decide (k ≤ S X)) := by
      apply monotone_compiles_truthTable
      intro X Y order
      apply Bool.le_iff_imp.mpr
      simp only [decide_eq_true_eq]
      exact fun proved => proved.trans (promisedWindowScore_mono P f n (3*K) order)
    exact ⟨_,promisedThirdTriple_of_score positive (by omega) S range parity bottomLegal bottomOdd tests⟩

end PEqualNP.ResolutionCover.SliceComparator
