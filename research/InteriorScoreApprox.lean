import CyclicLevelCompression
import CompressedHeightCompiler
import CriticalScoreCompiler

namespace PEqualNP.ResolutionCover.SliceComparator

open PEqualNP.Outside.L_lib_823 (Cb)

variable {n t g h : ℕ}
variable {f c : (Fin n → Bool) → Bool}

/-- The endpoint values of the critical score bound it on the entire cube. -/
theorem criticalScoreOfCut_interior (odd : n % 2 = 1)
    (bottom : f (fun _ => false) = true) (top : f (fun _ => true) = false)
    (cut : CriticalCut f c) (X : Fin n → Bool) :
    1 ≤ criticalScoreOfCut f c X ∧ criticalScoreOfCut f c X ≤ n-1 := by
  have bottomParity : OnParity f (fun _ => false) := by
    simp [OnParity,hammingWeight,bottom]
  have topParity : OnParity f (fun _ => true) := by
    simp [OnParity,hammingWeight,top,odd]
  have first : criticalScoreOfCut f c (fun _ => false) = 1 := by
    simp [criticalScoreOfCut,bottomParity,cut.bottom,hammingWeight]
  have last : criticalScoreOfCut f c (fun _ => true) = n-1 := by
    simp [criticalScoreOfCut,topParity,cut.top,hammingWeight]
  have low : (fun _ => false) ≤ X := fun _ => Bool.false_le _
  have high : X ≤ (fun _ => true) := fun _ => Bool.le_true _
  exact ⟨first.symm.trans_le (criticalScoreOfCut_mono f c cut low),
    (criticalScoreOfCut_mono f c cut high).trans_eq last⟩

/-- Overwrite cyclic levels of the critical score with a common fill bit. -/
def interiorScoreOverwrite (f c : (Fin n → Bool) → Bool) (t : ℕ)
    (seed : Fin ((n-2)+1) × Bool) (X : Fin n → Bool) : Bool :=
  let level := criticalScoreOfCut f c X-1
  overwriteCyclicLevel ((n-2)+1) (2*(2^t-1)) seed.1.val seed.2 (decide (level % 2 = 0)) level

private theorem interior_level_parity (cut : CriticalCut f c) {X : Fin n → Bool}
    (within : 1 ≤ criticalScoreOfCut f c X) :
    decide ((criticalScoreOfCut f c X-1) % 2 = 0) = f X := by
  have parity := criticalScoreOfCut_parity f c cut X
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  cases bit : f X <;> simp [bit] at parity ⊢ <;> omega

/-- Uniform start and fill give the same exact pointwise error count for all inputs. -/
theorem interiorScoreOverwrite_error_card (large : 3 ≤ n) (odd : n % 2 = 1)
    (bottom : f (fun _ => false) = true) (top : f (fun _ => true) = false)
    (cut : CriticalCut f c) (room : 2*(2^t-1) ≤ (n-2)+1) (X : Fin n → Bool) :
    (Finset.univ.filter (fun seed : Fin ((n-2)+1) × Bool => interiorScoreOverwrite f c t seed X ≠ f X)).card =
      (n-2)+1-2*(2^t-1) := by
  have bounds := criticalScoreOfCut_interior odd bottom top cut X
  let w : Fin ((n-2)+1) := ⟨criticalScoreOfCut f c X-1, by omega⟩
  have equals : decide (w.val % 2 = 0) = f X := interior_level_parity cut bounds.1
  change (Finset.univ.filter (fun seed : Fin ((n-2)+1) × Bool =>
    overwriteCyclicLevel ((n-2)+1) (2*(2^t-1)) seed.1.val seed.2
      (decide (w.val % 2 = 0)) w.val ≠ f X)).card = _
  simpa only [equals] using cyclicOverwrite_error_card room w (f X)

/-- Compile each resampled function by testing the original critical score
at the first level where a compressed threshold is reached. -/
theorem negation_compiles_interiorScoreOverwrite (large : 3 ≤ n) (odd : n % 2 = 1)
    (bottom : f (fun _ => false) = true) (top : f (fun _ => true) = false)
    (cut : CriticalCut f c) (room : 2*(2^t-1) ≤ (n-2)+1)
    (source : Cb (Fin n) g f) (classifier : Cb (Fin n) h c) (seed : Fin ((n-2)+1) × Bool) :
    NegationComputes (criticalScorePolynomialBound n g h) t (interiorScoreOverwrite f c t seed) := by
  classical
  let levels := (n-2)+1
  let span := 2*(2^t-1)
  let level (X : Fin n → Bool) := criticalScoreOfCut f c X-1
  let adjusted (w : ℕ) := cyclicLevelScore levels span seed.1.val seed.2 (decide (w % 2 = 0)) w
  let S (X : Fin n → Bool) := adjusted (level X)
  let A := bandGateBudget n 1 (criticalCutThresholdBudget n g h)
  have bounds := criticalScoreOfCut_interior odd bottom top cut
  have levelBound (X : Fin n → Bool) : level X < levels := by
    have := bounds X
    dsimp [level,levels]
    omega
  have levelsMono {u v : ℕ} (low : u < levels) (high : v < levels) (order : u ≤ v) :
      adjusted u ≤ adjusted v :=
    cyclicLevelScore_le_of_le low high order (fun same => by rw [same])
  have positive : 0 < (2 : ℕ)^t := pow_pos (by decide) _
  have successor : 2^t-1+1 = 2^t := by omega
  have scoreRange (X : Fin n → Bool) : S X < 2*2^t := by
    simpa only [S,adjusted,span,successor] using
      cyclicLevelScore_lt (K := 2^t-1) seed.2 (decide (level X % 2 = 0)) seed.1.isLt (levelBound X)
  have scoreParity (X : Fin n → Bool) : S X % 2 = (interiorScoreOverwrite f c t seed X).toNat :=
    cyclicLevelScore_parity levels span seed.1.val seed.2 (decide (level X % 2 = 0)) (level X)
  have thresholds (j : ℕ) : MonotoneComputes A (fun X => decide (j ≤ S X)) := by
    by_cases reached : ∃ w : ℕ, w < levels ∧ j ≤ adjusted w
    · let k := Nat.find reached
      have first : k < levels ∧ j ≤ adjusted k := Nat.find_spec reached
      apply (monotone_criticalScore_threshold cut (t := k+1) (by omega) source classifier).congr
      intro X
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      constructor
      · intro enough
        have order : k ≤ level X := by dsimp [level]; omega
        exact first.2.trans (levelsMono first.1 (levelBound X) order)
      · intro accepts
        have order : k ≤ level X := Nat.find_min' reached ⟨levelBound X,accepts⟩
        have oldPositive := (bounds X).1
        dsimp [level] at order
        omega
    · apply (monotone_criticalScore_threshold cut (t := n) (by omega) source classifier).congr
      intro X
      have before : ¬ n ≤ criticalScoreOfCut f c X := by have := (bounds X).2; omega
      have absent : ¬ j ≤ S X := fun h => reached ⟨level X,levelBound X,h⟩
      simp [before,absent]
  obtain ⟨C,fit,nots,correct⟩ := negation_compiles_of_score_thresholds (M := 2^t) (r := t)
    S scoreParity scoreRange positive le_rfl (fun j _ _ => thresholds j)
  have terms : (2^t-1)+2^t ≤ n := by omega
  have wiring : 4*(2^t-1)+2*(2^t) ≤ 3*n := by omega
  have gateBudget : (2^t-1)*A+2^t*A+4*(2^t-1)+2*(2^t) ≤ criticalScorePolynomialBound n g h := by
    have slots : (2^t-1)*A+2^t*A ≤ n*A := by
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul_right A terms
    calc
      _ ≤ n*A+3*n := by omega
      _ = _ := by
        unfold A criticalScorePolynomialBound bandGateBudget criticalCutThresholdBudget hammingWeightThresholdBudget
        ring
  exact ⟨C,⟨fit.1,fit.2.1,fit.2.2.1,fit.2.2.2.trans gateBudget⟩,nots,correct⟩

end PEqualNP.ResolutionCover.SliceComparator
