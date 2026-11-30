import EmpiricalRankCompiler
import SamplePointwiseError
import PerTargetRankOptimal

namespace PEqualNP.ResolutionCover.SliceComparator

open scoped BigOperators

variable {n D s t r : ℕ} {f : (Fin n → Bool) → Bool}

/-- Slack reserved for sampling when the desired rank bound is D. -/
noncomputable def pointwiseSamplingMargin (D t : ℕ) (ε : ℝ) : ℝ :=
  (((D : ℝ)+1)*(1-2*ε)-((2^t-1 : ℕ) : ℝ))/(4*((D : ℝ)+1))

theorem pointwiseSamplingMargin_spec (εNonneg : 0 ≤ ε)
    (strict : ((2^t-1 : ℕ) : ℝ) < ((D+1 : ℕ) : ℝ)*(1-2*ε)) :
    let δ := pointwiseSamplingMargin D t ε
    0 < δ ∧ δ ≤ 1 ∧ (0 ≤ ε+δ ∧ ε+δ ≤ 1) ∧
      ((2^t-1 : ℕ) : ℝ) < ((D+1 : ℕ) : ℝ)*(1-2*(ε+δ)) := by
  let K : ℝ := ((2^t-1 : ℕ) : ℝ)
  let M : ℝ := (D : ℝ)+1
  let δ := pointwiseSamplingMargin D t ε
  have KNonneg : 0 ≤ K := Nat.cast_nonneg _
  have MPos : 0 < M := by dsimp [M]; positivity
  have room : K < M*(1-2*ε) := by simpa only [K,M,Nat.cast_add,Nat.cast_one] using strict
  have marginPos : 0 < δ := div_pos (sub_pos.mpr room) (by positivity)
  have product : 4*M*δ = M*(1-2*ε)-K := by
    change 4*M*((M*(1-2*ε)-K)/(4*M)) = _
    field_simp
  have carried : K < M*(1-2*(ε+δ)) := by nlinarith
  have belowHalf : ε+δ < 1/2 := by
    by_contra! high
    have neg := mul_nonpos_of_nonneg_of_nonpos MPos.le (show 1-2*(ε+δ) ≤ 0 by linarith)
    linarith
  refine ⟨marginPos,by linarith,⟨by linarith,by linarith⟩,?_⟩
  simpa only [K,M,Nat.cast_add,Nat.cast_one] using carried

variable {I : Type*} [Fintype I]

/-- Pointwise approximation on a promise gives a global score of small
range for a completion. The approximation routines need only be correct
on the promised inputs. -/
theorem bounded_score_completion_of_pointwise_error
    (P : (Fin n → Bool) → Prop)
    (F : I → (Fin n → Bool) → Bool) (compiled : ∀ i, NegationComputes s t (F i))
    (mass : I → ℝ) (nonneg : ∀ i, 0 ≤ mass i) (total : ∑ i, mass i = 1) (ε : ℝ)
    (error : ∀ X, P X → (∑ i, if F i X = f X then 0 else mass i) ≤ ε)
    (εNonneg : 0 ≤ ε) (strict : ((2^t-1 : ℕ) : ℝ) < ((D+1 : ℕ) : ℝ)*(1-2*ε))
    (L : ℕ) (room : (n : ℝ) < (L : ℝ)*(pointwiseSamplingMargin D t ε)^2/4) :
    ∃ f' : (Fin n → Bool) → Bool, (∀ X, P X → f' X = f X) ∧
      ∃ S : (Fin n → Bool) → ℕ, Monotone S ∧ (∀ X, S X ≤ 2*D+1) ∧
        (∀ X, S X % 2 = (f' X).toNat) ∧
        ∀ k, MonotoneComputes (empiricalRankGateBudget L s t) (fun X => decide (k ≤ S X)) := by
  let δ := pointwiseSamplingMargin D t ε
  obtain ⟨δPos,δSmall,range,gap⟩ := pointwiseSamplingMargin_spec εNonneg strict
  obtain ⟨sample,errors,floorBound⟩ :=
    exists_samples_of_pointwise_error_on f F P mass nonneg total ε δ δPos δSmall range error L room
  have positive : 0 < L := by
    by_contra! zero
    have noSamples : L = 0 := by omega
    simp [noSamples] at room
    exact (not_lt_of_ge (Nat.cast_nonneg n)) room
  obtain ⟨margin,count⟩ := empirical_error_preserves_gap L D t _ positive floorBound gap
  exact empirical_completion_score_of_negationComputes P (fun j => F (sample j))
    (fun j => compiled (sample j)) errors margin count

theorem bounded_score_of_pointwise_error
    (F : I → (Fin n → Bool) → Bool) (compiled : ∀ i, NegationComputes s t (F i))
    (mass : I → ℝ) (nonneg : ∀ i, 0 ≤ mass i) (total : ∑ i, mass i = 1) (ε : ℝ)
    (error : ∀ X, (∑ i, if F i X = f X then 0 else mass i) ≤ ε)
    (εNonneg : 0 ≤ ε) (strict : ((2^t-1 : ℕ) : ℝ) < ((D+1 : ℕ) : ℝ)*(1-2*ε))
    (L : ℕ) (room : (n : ℝ) < (L : ℝ)*(pointwiseSamplingMargin D t ε)^2/4) :
    ∃ S : (Fin n → Bool) → ℕ, Monotone S ∧ (∀ X, S X ≤ 2*D+1) ∧
      (∀ X, S X % 2 = (f X).toNat) ∧
      ∀ k, MonotoneComputes (empiricalRankGateBudget L s t) (fun X => decide (k ≤ S X)) := by
  obtain ⟨f',correct,S,mono,range,parity,thresholds⟩ :=
    bounded_score_completion_of_pointwise_error (fun _ => True) F compiled mass nonneg total ε
      (fun X _ => error X) εNonneg strict L room
  exact ⟨S,mono,range,fun X => (parity X).trans (congrArg Bool.toNat (correct X trivial)),thresholds⟩

def pointwiseExactGateBudget (D L s t : ℕ) : ℕ :=
  perTargetApproxGateBudget D (empiricalRankGateBudget L s t)

theorem negation_compiles_bounded_parity_score {a : ℕ} (S : (Fin n → Bool) → ℕ)
    (range : ∀ X, S X ≤ 2*D+1) (parity : ∀ X, S X % 2 = (f X).toNat)
    (thresholds : ∀ k, MonotoneComputes a (fun X => decide (k ≤ S X)))
    (power : D+1 ≤ 2^r) : NegationComputes (perTargetApproxGateBudget D a) r f := by
  have scoreRange (X : Fin n → Bool) : S X < 2*(D+1) := by have := range X; omega
  have budget : (D+1-1)*a+(D+1)*a+4*(D+1-1)+2*(D+1) = perTargetApproxGateBudget D a := by
    simp only [Nat.add_sub_cancel]
    unfold perTargetApproxGateBudget
    ring
  rw [← budget]
  exact negation_compiles_of_score_thresholds (M := D+1) S parity scoreRange
    (by omega) power (fun k _ _ => thresholds k)

/-- Derandomize at the desired number of NOT gates, preserving the
promise and with a bound independent of the distribution's support. -/
theorem exact_completion_of_pointwise_error
    (P : (Fin n → Bool) → Prop)
    (F : I → (Fin n → Bool) → Bool) (compiled : ∀ i, NegationComputes s t (F i))
    (mass : I → ℝ) (nonneg : ∀ i, 0 ≤ mass i) (total : ∑ i, mass i = 1) (ε : ℝ)
    (error : ∀ X, P X → (∑ i, if F i X = f X then 0 else mass i) ≤ ε)
    (εNonneg : 0 ≤ ε) (strict : ((2^t-1 : ℕ) : ℝ) < ((D+1 : ℕ) : ℝ)*(1-2*ε))
    (L : ℕ) (room : (n : ℝ) < (L : ℝ)*(pointwiseSamplingMargin D t ε)^2/4)
    (power : D+1 ≤ 2^r) :
    ∃ f' : (Fin n → Bool) → Bool, (∀ X, P X → f' X = f X) ∧
      NegationComputes (pointwiseExactGateBudget D L s t) r f' := by
  obtain ⟨f',correct,S,_,range,parity,thresholds⟩ :=
    bounded_score_completion_of_pointwise_error P F compiled mass nonneg total ε error εNonneg strict L room
  exact ⟨f',correct,negation_compiles_bounded_parity_score S range parity thresholds power⟩

theorem exact_of_pointwise_error
    (F : I → (Fin n → Bool) → Bool) (compiled : ∀ i, NegationComputes s t (F i))
    (mass : I → ℝ) (nonneg : ∀ i, 0 ≤ mass i) (total : ∑ i, mass i = 1) (ε : ℝ)
    (error : ∀ X, (∑ i, if F i X = f X then 0 else mass i) ≤ ε)
    (εNonneg : 0 ≤ ε) (strict : ((2^t-1 : ℕ) : ℝ) < ((D+1 : ℕ) : ℝ)*(1-2*ε))
    (L : ℕ) (room : (n : ℝ) < (L : ℝ)*(pointwiseSamplingMargin D t ε)^2/4)
    (power : D+1 ≤ 2^r) : NegationComputes (pointwiseExactGateBudget D L s t) r f := by
  obtain ⟨S,_,range,parity,thresholds⟩ :=
    bounded_score_of_pointwise_error F compiled mass nonneg total ε error εNonneg strict L room
  exact negation_compiles_bounded_parity_score S range parity thresholds power

/-- Exact circuits give fast randomized samples by compiling their
monotone score comparisons after level compression. -/
theorem exact_implies_pointwise (compiled : NegationComputes s r f) (t : ℕ) :
    let D := 2^r-1
    ∃ F : PerTargetSeed D → (Fin n → Bool) → Bool,
      (∀ i, NegationComputes (perTargetApproxGateBudget D (s+r)) t (F i)) ∧
      ∀ X, (∑ i, if F i X = f X then 0 else perTargetUniformMass D) ≤
        ((D-(2^t-1) : ℕ) : ℝ)/(2*(D : ℝ)) := by
  let D := 2^r-1
  obtain ⟨R,_,_,below,threshold,guard⟩ := monotone_rank_guards_of_negationComputes compiled
  have Rcap (X : Fin n → Bool) : R X ≤ D := by have := below X; dsimp [D]; omega
  obtain ⟨_,range,parity,thresholds⟩ := monotone_parity_score_of_rank_guards R Rcap threshold guard
  let S := parityScoreOfRank R f
  exact ⟨perTargetApprox S D t,
    fun i => negation_compiles_perTargetApprox S D t (fun k _ _ => thresholds k) i,
    fun X => perTargetApprox_pointwise_error_le S D t parity range X⟩

end PEqualNP.ResolutionCover.SliceComparator
