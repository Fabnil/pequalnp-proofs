import RankBarrierDescents
import RankBarrierCompiler
import RankProbeRobust
import PerTargetRankOptimal

namespace PEqualNP.ResolutionCover.SliceComparator.RankBarrier

open PEqualNP.Outside.L_lib_823 (Cb)
open scoped BigOperators

variable {n q g s t : ℕ} {h : (Fin n → Bool) → Bool}

private theorem hasRankDropPairs_of_path {f : Word n q → Bool} {A B : Word n q}
    (ends : A ≤ B) (path : Fin (2*q) → Word n q) (grows : Monotone path)
    (lower : ∀ j, A ≤ path j) (upper : ∀ j, path j ≤ B)
    (parity : ∀ j, f (path j) = decide (j.val % 2 = 0)) : HasRankDropPairs f q A B := by
  refine ⟨ends,path ∘ dropBefore,path ∘ dropAfter,?_,?_⟩
  · intro i
    refine ⟨lower _,grows (by change 2*i.val ≤ 2*i.val+1; omega),upper _,?_,?_⟩
    · change f (path (dropBefore i)) = true
      rw [parity,dropBefore_val]
      exact decide_eq_true (by omega)
    · change f (path (dropAfter i)) = false
      rw [parity,dropAfter_val]
      exact decide_eq_false (by omega)
  · intro i j earlier
    apply grows
    change 2*i.val+1 ≤ 2*j.val
    change i.val < j.val at earlier
    omega

private theorem project_pivot (z : Fin n → Bool) : rankProbePivot (pivotSource n q) z = pivot q z :=
  funext fun i => (pivot_eq_project z i).symm

theorem target_positive_pairs (z : Fin n → Bool) (yes : h z = true) :
    HasRankDropPairs (target h) q (fun _ => false) (rankProbePivot (pivotSource n q) z) := by
  rw [project_pivot]
  exact hasRankDropPairs_of_path (fun _ => Bool.false_le _) (leftPath q z) (leftPath_mono z)
    (fun _ _ => Bool.false_le _) (leftPath_le_pivot z) (target_leftPath yes)

theorem target_negative_pairs (z : Fin n → Bool) (no : h z = false) :
    HasRankDropPairs (target h) q (rankProbePivot (pivotSource n q) z) (fun _ => true) := by
  rw [project_pivot]
  exact hasRankDropPairs_of_path (fun _ => Bool.le_true _) (rightPath q z) (rightPath_mono z)
    (pivot_le_rightPath z) (fun _ _ => Bool.le_true _) (target_rightPath no)

/-- At the unrestricted-size optimum, each sample with positive mass
contains enough gates to compute the monotone source exactly. -/
theorem optimal_target_sample_decides_source {I : Type*} [Fintype I]
    (F : I → Word n q → Bool) (size : I → ℕ) (compiled : ∀ j, NegationComputes (size j) t (F j))
    (mass : I → ℝ) (nonneg : ∀ j, 0 ≤ mass j) (total : ∑ j, mass j = 1) (ε : ℝ)
    (error : ∀ X, (∑ j, if F j X = target h X then 0 else mass j) ≤ ε)
    (optimal : ((2^t-1 : ℕ) : ℝ) ≤ (q : ℝ)*(1-2*ε)) (positive : 0 < t)
    {i : I} (live : 0 < mass i) : MonotoneComputes (size i+t) h :=
  monotone_of_optimal_rank_probe_at_sample (pivotSource n q) target_positive_pairs target_negative_pairs
    F size compiled mass nonneg total ε error optimal positive live

/-- Below the threshold by an explicit margin, a common size bound on
the samples gives a monotone circuit bound independent of support size. -/
theorem target_error_decides_source {I : Type*} [Fintype I]
    (F : I → Word n q → Bool) (compiled : ∀ j, NegationComputes s t (F j))
    (mass : I → ℝ) (nonneg : ∀ j, 0 ≤ mass j) (total : ∑ j, mass j = 1) (ε : ℝ)
    (error : ∀ X, (∑ j, if F j X = target h X then 0 else mass j) ≤ ε)
    (positive : 0 < t) (δ : ℝ) (deltaPos : 0 < δ) (deltaSmall : δ ≤ 1)
    (margin : ((2^t-1 : ℕ) : ℝ)*(1/2+δ) ≤ (q : ℝ)*(1-2*ε))
    (l : ℕ) (room : (n : ℝ) < (l : ℝ)*δ^2/4) :
    let M := l*(2^t-1)
    MonotoneComputes (M*(s+t)+M*(M-1)) h :=
  monotone_of_rank_probe_with_margin (pivotSource n q) target_positive_pairs target_negative_pairs
    F compiled mass nonneg total ε error positive δ deltaPos deltaSmall margin l room

theorem target_quarter_gap_decides_source {I : Type*} [Fintype I]
    (F : I → Word n q → Bool) (compiled : ∀ j, NegationComputes s t (F j))
    (mass : I → ℝ) (nonneg : ∀ j, 0 ≤ mass j) (total : ∑ j, mass j = 1)
    (positive : 0 < q) (power : q+1 = 2^t) (η : ℝ) (gap : 0 < η) (gapSmall : η ≤ 1/4)
    (error : ∀ X, (∑ j, if F j X = target h X then 0 else mass j) ≤ 1/4-η)
    (l : ℕ) (room : (n : ℝ) < (l : ℝ)*η^2) :
    let M := l*q
    MonotoneComputes (M*(s+t)+M*(M-1)) h := by
  have tPos : 0 < t := by
    cases t
    · simp at power
      omega
    · omega
  have count : 2^t-1 = q := by omega
  have margin : ((2^t-1 : ℕ) : ℝ)*(1/2+2*η) ≤ (q : ℝ)*(1-2*(1/4-η)) := by
    rw [count]
    ring_nf
    exact le_rfl
  have sampleBound : (n : ℝ) < (l : ℝ)*(2*η)^2/4 := by
    convert room using 1
    ring
  simpa only [count] using target_error_decides_source F compiled mass nonneg total (1/4-η) error
    tPos (2*η) (by linarith) (by linarith) margin l sampleBound

/-- The first canonical rank threshold inherits the full monotone
circuit complexity of the source, even with unrestricted ordinary size. -/
theorem target_canonical_threshold_decides_source (positive : 0 < q) (mono : Monotone h)
    (compiled : MonotoneComputes s (fun X : Word n q => decide (1 ≤ dropCount (target h) X))) :
    MonotoneComputes s h := by
  apply (compiled.rankProbe (pivotSource n q)).congr
  intro z
  rw [project_pivot,target_dropCount_pivot mono]
  cases h z
  · rfl
  · exact decide_eq_true positive

def smallApproxBudget (n q g : ℕ) : ℕ :=
  perTargetApproxGateBudget (2*q) (scoreThresholdBudget n q g)

/-- Compile from the two inexpensive monotone scores, whose sum ranges
over twice as many descending pairs as the target actually has. -/
theorem target_approximation (source : Cb (Fin n) g h) :
    ∃ F : PerTargetSeed (2*q) → Word n q → Bool,
      (∀ j, NegationComputes (smallApproxBudget n q g) t (F j)) ∧
      ∀ X, (∑ j, if F j X = target h X then 0 else perTargetUniformMass (2*q)) ≤
        ((2*q-(2^t-1) : ℕ) : ℝ)/(2*((2*q : ℕ) : ℝ)) := by
  obtain ⟨S,range,parity,thresholds⟩ := exists_cheap_score (q := q) source
  refine ⟨perTargetApprox S (2*q) t,fun j => ?_,fun X => ?_⟩
  · exact negation_compiles_perTargetApprox S (2*q) t (fun j _ _ => thresholds j) j
  · exact perTargetApprox_pointwise_error_le S (2*q) t parity (fun X => by have := range X; omega) X

/-- At the exact inversion budget, small circuits attain pointwise error
one quarter. The exact target itself needs only one extra negation. -/
theorem target_approximation_quarter (source : Cb (Fin n) g h)
    (positive : 0 < q) (power : q+1 = 2^t) :
    ∃ F : PerTargetSeed (2*q) → Word n q → Bool,
      (∀ j, NegationComputes (smallApproxBudget n q g) t (F j)) ∧
      ∀ X, (∑ j, if F j X = target h X then 0 else perTargetUniformMass (2*q)) ≤ 1/4 := by
  obtain ⟨F,compiled,error⟩ := target_approximation (q := q) (t := t) source
  refine ⟨F,compiled,fun X => (error X).trans_eq ?_⟩
  have count : 2*q-(2^t-1) = q := by omega
  rw [count]
  push_cast
  have castPos : 0 < (q : ℝ) := by exact_mod_cast positive
  field_simp
  ring

end PEqualNP.ResolutionCover.SliceComparator.RankBarrier
