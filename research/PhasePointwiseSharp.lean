import PointwiseScoreTransfer
import PhaseRankGap

namespace PEqualNP.ResolutionCover.SliceComparator.RankBarrier

open PEqualNP.Outside.L_lib_823 (Cb)
open scoped BigOperators

variable {n p a g s t r : ℕ} {h : (Fin n → Bool) → Bool}

private theorem rank_gap_of_pairs {m q : ℕ} {f : (Fin m → Bool) → Bool}
    {A B : Fin m → Bool} (pairs : HasRankDropPairs f q A B)
    (R : (Fin m → Bool) → ℕ) (mono : Monotone R)
    (rises : ∀ ⦃X Y⦄, X ≤ Y → f X = true → f Y = false → R X < R Y) :
    q+R A ≤ R B := by
  have count := pairs.averaged_gap (fun _ : Unit => f) (fun _ => R)
    (fun _ => mono) (fun _ _ _ ordered one zero => rises ordered one zero)
    (fun _ => 1) (fun _ => by norm_num) (by simp) 0 (fun _ => by simp)
  have gap : (q : ℝ) ≤ (R B : ℝ)-(R A : ℝ) := by simpa using count
  exact_mod_cast (le_sub_iff_add_le.mp gap)

/-- A bounded score for the phase target determines the probe bit by one
threshold at the projected pivot. -/
theorem phase_score_threshold_reads (S : PhaseWord n p → ℕ) (mono : Monotone S)
    (cap : ∀ X, S X ≤ 2*(p+1)+1)
    (parity : ∀ X, S X % 2 = (phaseTarget h X).toNat) (z : Fin n → Bool) :
    decide (2*(p+1) ≤ S (rankProbePivot (phasePivotSource n p) z)) = h z := by
  let R (X : PhaseWord n p) := S X/2
  have rankMono : Monotone R := fun _ _ ordered => Nat.div_le_div_right (mono ordered)
  have capRank (X : PhaseWord n p) : R X ≤ p+1 := by
    have range := cap X
    dsimp [R]
    omega
  have rises ⦃X Y : PhaseWord n p⦄ (ordered : X ≤ Y)
      (one : phaseTarget h X = true) (zero : phaseTarget h Y = false) : R X < R Y := by
    have first := parity X
    have second := parity Y
    have nondec := mono ordered
    simp only [one,zero,Bool.toNat_true,Bool.toNat_false] at first second
    dsimp [R]
    omega
  cases hz : h z
  · have bound := rank_gap_of_pairs (phase_target_negative_pairs (p:=p) z hz) R rankMono rises
    have top := capRank (fun _ => true)
    have below : ¬ 2*(p+1) ≤ S (rankProbePivot (phasePivotSource n p) z) := by
      dsimp only [R] at bound top
      omega
    simp [below]
  · have bound := rank_gap_of_pairs (phase_target_positive_pairs (p:=p) z hz) R rankMono rises
    have above : 2*(p+1) ≤ S (rankProbePivot (phasePivotSource n p) z) := by
      dsimp only [R] at bound
      omega
    simp [above]

theorem phase_monotone_of_bounded_parity_score (S : PhaseWord n p → ℕ) (mono : Monotone S)
    (cap : ∀ X, S X ≤ 2*(p+1)+1)
    (parity : ∀ X, S X % 2 = (phaseTarget h X).toNat)
    (thresholds : ∀ k, MonotoneComputes a (fun X => decide (k ≤ S X))) :
    MonotoneComputes a h :=
  ((thresholds (2*(p+1))).rankProbe (phasePivotSource n p)).congr
    (phase_score_threshold_reads S mono cap parity)

noncomputable def phasePointwiseBoundary (p t : ℕ) : ℝ :=
  ((p+2-(2^t-1) : ℕ) : ℝ)/(2*((p+2 : ℕ) : ℝ))

theorem phasePointwiseBoundary_eq_half_sub (fit : 2^t-1 ≤ p+2) :
    phasePointwiseBoundary p t =
      1/2-((2^t-1 : ℕ) : ℝ)/(2*((p+2 : ℕ) : ℝ)) := by
  unfold phasePointwiseBoundary
  rw [Nat.cast_sub fit,sub_div]
  have positive : 0 < ((p+2 : ℕ) : ℝ) := by positivity
  field_simp

theorem phasePointwiseBoundary_same_not_budget (power : p+2 = 2^r) :
    phasePointwiseBoundary p r = 1/(2*((p+2 : ℕ) : ℝ)) := by
  unfold phasePointwiseBoundary
  rw [show p+2-(2^r-1) = 1 by omega,Nat.cast_one]

/-- Every finite pointwise approximation strictly below the boundary yields
a monotone circuit for the probe function, independently of support size. -/
theorem phase_monotone_of_pointwise_error_below {I : Type*} [Fintype I]
    (F : I → PhaseWord n p → Bool) (compiled : ∀ i, NegationComputes s t (F i))
    (mass : I → ℝ) (nonneg : ∀ i, 0 ≤ mass i) (total : ∑ i, mass i = 1) (ε : ℝ)
    (error : ∀ X, (∑ i, if F i X = phaseTarget h X then 0 else mass i) ≤ ε)
    (εNonneg : 0 ≤ ε) (below : ε < phasePointwiseBoundary p t)
    (L : ℕ) (room : (((3*n+1+4*1)+(2*p+1) : ℕ) : ℝ) <
      (L : ℝ)*(pointwiseSamplingMargin (p+1) t ε)^2/4) :
    MonotoneComputes (empiricalRankGateBudget L s t) h := by
  have fit : 2^t-1 ≤ p+2 := by
    by_contra! above
    have zero : phasePointwiseBoundary p t = 0 := by
      simp [phasePointwiseBoundary,Nat.sub_eq_zero_of_le above.le]
    linarith
  have strict : ((2^t-1 : ℕ) : ℝ) < ((p+1+1 : ℕ) : ℝ)*(1-2*ε) := by
    have denom : (0 : ℝ) < 2*((p+2 : ℕ) : ℝ) := by positivity
    unfold phasePointwiseBoundary at below
    rw [Nat.cast_sub fit] at below
    have separated := (lt_div_iff₀ denom).mp below
    change ((2^t-1 : ℕ) : ℝ) < ((p+2 : ℕ) : ℝ)*(1-2*ε)
    linarith
  obtain ⟨S,mono,cap,parity,thresholds⟩ := bounded_score_of_pointwise_error
    (f := phaseTarget h) F compiled mass nonneg total ε error εNonneg strict L room
  exact phase_monotone_of_bounded_parity_score S mono cap parity thresholds

def phasePointwiseGateBudget (n p g : ℕ) : ℕ :=
  perTargetApproxGateBudget (p+2) (phaseThresholdBudget n p g)

/-- A uniform family of small circuits attains the boundary. The last
conjunct exhibits an input attaining this family's worst pointwise error. -/
theorem phase_pointwise_at_boundary (mono : Monotone h) (source : Cb (Fin n) g h) (t : ℕ) :
    ∃ F : PerTargetSeed (p+2) → PhaseWord n p → Bool,
      (∀ i, NegationComputes (phasePointwiseGateBudget n p g) t (F i)) ∧
      (∀ X, (∑ i, if F i X = phaseTarget h X then 0 else perTargetUniformMass (p+2)) ≤
        phasePointwiseBoundary p t) ∧
      ∃ X, (∑ i, if F i X = phaseTarget h X then 0 else perTargetUniformMass (p+2)) =
        phasePointwiseBoundary p t := by
  classical
  obtain ⟨S,cap,parity,thresholds⟩ := phase_exists_cheap_score (p:=p) source
  have range (X : PhaseWord n p) : S X ≤ 2*(p+2)+1 := (cap X).trans (Nat.le_succ _)
  let F := perTargetApprox S (p+2) t
  refine ⟨F,fun i => negation_compiles_perTargetApprox S (p+2) t (fun k _ _ => thresholds k) i,
    fun X => perTargetApprox_pointwise_error_le S (p+2) t parity range X,?_⟩
  let top : PhaseWord n p := fun _ => true
  have positive : 0 < dropCount (phaseTarget h) top := by
    rw [show dropCount (phaseTarget h) top = p+1 from phase_target_dropCount mono]
    omega
  obtain ⟨W,cert⟩ := dropCount_certificate (phaseTarget h) top
  let first : Fin (dropCount (phaseTarget h) top) := ⟨0,positive⟩
  let X := W (dropBefore first)
  have one : phaseTarget h X = true := (cert.2.2 first).1
  have inside : 0 < S X ∧ S X ≤ 2*(p+2) := by
    have odd := parity X
    simp only [one,Bool.toNat_true] at odd
    exact ⟨by omega,cap X⟩
  let wrong := Finset.univ.filter (fun i : PerTargetSeed (p+2) => F i X ≠ phaseTarget h X)
  have count : wrong.card = 2*(p+2-(2^t-1)) := by
    change (Finset.univ.filter (fun i : PerTargetSeed (p+2) =>
      perTargetApprox S (p+2) t i X ≠ phaseTarget h X)).card = _
    rw [perTargetApprox_error_card S (p+2) t parity range X,ite_eq_left inside]
  refine ⟨X,?_⟩
  calc
    _ = ∑ _ ∈ wrong, perTargetUniformMass (p+2) := by
      rw [show wrong = Finset.univ.filter _ from rfl,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases agrees : F i X = phaseTarget h X <;> simp [agrees]
    _ = _ := by
      rw [Finset.sum_const,nsmul_eq_mul,count,perTargetUniformMass,perTargetSeed_card_of_pos (by omega)]
      unfold phasePointwiseBoundary
      push_cast
      have denomPos : (0 : ℝ) < (p : ℝ)+2 := by positivity
      field_simp
      ring

/-- The phase target is exactly feasible at any NOT budget covering its
descent number. Here the size bound is unrestricted. -/
theorem phase_exact_feasibility_iff (mono : Monotone h) :
    (∃ s, NegationComputes s r (phaseTarget (p:=p) h)) ↔ p+2 ≤ 2^r := by
  let f := phaseTarget (p:=p) h
  have d : maximumDrops f = p+1 := phase_target_dropCount mono
  constructor
  · rintro ⟨s,compiled⟩
    have bound := dropCount_lt_of_negationComputes compiled (fun _ => true)
    change maximumDrops f < 2^r at bound
    omega
  · intro fit
    have cap (X : PhaseWord n p) : dropScore f X ≤ 2*(p+1)+1 := by
      simpa only [d] using dropScore_le f X
    have thresholds (k : ℕ) :
        MonotoneComputes (monotoneTruthTableBudget ((3*n+1+4*1)+(2*p+1)))
          (fun X => decide (k ≤ dropScore f X)) := by
      apply monotone_compiles_truthTable
      intro X Y order
      apply Bool.le_iff_imp.mpr
      simp only [decide_eq_true_eq]
      exact fun above => above.trans (dropScore_mono f order)
    exact ⟨_,negation_compiles_bounded_parity_score (dropScore f) cap (dropScore_parity f) thresholds fit⟩

/-- At a NOT budget whose rank range is no larger than the descent
number, exact implementations expose the same monotone probe test. -/
theorem phase_monotone_of_exact_at_budget (compiled : NegationComputes s r (phaseTarget (p:=p) h))
    (limit : 2^r ≤ p+2) : MonotoneComputes (s+r) h := by
  obtain ⟨R,_,_,range,thresholds,guards⟩ := monotone_rank_guards_of_negationComputes compiled
  have cap (X : PhaseWord n p) : R X ≤ p+1 := by
    have below := range X
    omega
  obtain ⟨mono,scoreCap,parity,scoreTests⟩ := monotone_parity_score_of_rank_guards R cap thresholds guards
  exact phase_monotone_of_bounded_parity_score (parityScoreOfRank R (phaseTarget h))
    mono scoreCap parity scoreTests

end PEqualNP.ResolutionCover.SliceComparator.RankBarrier
