import CalibratedCoverPeaks

namespace PEqualNP.ResolutionCover.ScaledMaxPlus

open PEqualNP.ProofComplexity (Satisfies)
open PerfectCover (Triple perfectCNF)
open BalancedSlice (rankProbe rank_cover_probe_value rank_cover_score_le_top)
open Polytope (matchingPolytope matching_total point selectedCoordinates weightedScore)
open scoped BigOperators

/-- Each gate is convex as a function of the input weights. -/
theorem eval_segment_le {V : Type} {s : ℕ} (C : Circuit V s) (a b : V → ℝ)
    {t : ℝ} (nonnegative : 0 ≤ t) (atMostOne : t ≤ 1) (g : Fin s) :
    eval C (fun v => (1-t)*a v+t*b v) g ≤ (1-t)*eval C a g+t*eval C b g := by
  have leftWeight : 0 ≤ 1-t := sub_nonneg.mpr atMostOne
  have step (w : V → ℝ) : eval C w g = match C.gates g with
      | .input v => w v
      | .constant c => c
      | .maximum l r => max (eval C w (child g l)) (eval C w (child g r))
      | .add l r => eval C w (child g l) + eval C w (child g r)
      | .scale c _ z => c * eval C w (child g z) := by
    rw [eval]
    cases C.gates g <;> rfl
  rw [step (fun v => (1-t)*a v+t*b v), step a, step b]
  cases C.gates g with
  | input v => rfl
  | constant c => rw [show (1-t)*c+t*c = c by ring]
  | maximum l r =>
    apply max_le
    · exact (eval_segment_le C a b nonnegative atMostOne (child g l)).trans
        (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) leftWeight)
          (mul_le_mul_of_nonneg_left (le_max_left _ _) nonnegative))
    · exact (eval_segment_le C a b nonnegative atMostOne (child g r)).trans
        (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) leftWeight)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) nonnegative))
  | add l r =>
    have left := eval_segment_le C a b nonnegative atMostOne (child g l)
    have right := eval_segment_le C a b nonnegative atMostOne (child g r)
    simpa only [mul_add, add_add_add_comm] using add_le_add left right
  | scale c positive z =>
    have inside := eval_segment_le C a b nonnegative atMostOne (child g z)
    have lifted := mul_le_mul_of_nonneg_left inside positive.le
    simpa only [mul_add, mul_left_comm c (1-t), mul_left_comm c t] using lifted
termination_by g.val
decreasing_by all_goals exact child_lt _ _

/-- Midpoint between the uniform weight-one input and `w`. -/
noncomputable def halfWeight {V : Type} (w : V → ℝ) : V → ℝ := fun v => (1+w v)/2

theorem eval_halfWeight_le {V : Type} {s : ℕ} (C : Circuit V s) (w : V → ℝ) (g : Fin s) :
    eval C (halfWeight w) g ≤ (eval C (fun _ => 1) g+eval C w g)/2 := by
  have weights : halfWeight w = fun v => (1-(1/2:ℝ))*1+(1/2:ℝ)*w v := by
    funext v
    unfold halfWeight
    ring
  rw [weights]
  have convex := eval_segment_le C (fun _ => 1) w (t := 1/2) (by norm_num) (by norm_num) g
  linarith only [convex]

theorem weightedScore_halfWeight_eq {V : Type} [Fintype V] (w p : V → ℝ) :
    weightedScore (halfWeight w) p = ((∑ v, p v)+weightedScore w p)/2 := by
  unfold weightedScore halfWeight
  simp only [div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem weightedScore_halfWeight {B : Finset Triple} {q : ℕ}
    (firstShore : (B.image (fun row => row 0)).card = q) (w : ↥B → ℝ)
    (b : ↥B → Bool) (fit : Satisfies b (perfectCNF B)) :
    weightedScore (halfWeight w) (point b) = ((q:ℝ)+weightedScore w (point b))/2 := by
  have belongs : point b ∈ matchingPolytope B := subset_convexHull ℝ _ ⟨b, fit, rfl⟩
  have count : (∑ v : ↥B, point b v) = (q:ℝ) := by
    simpa only [weightedScore, one_mul, firstShore] using matching_total B (point b) belongs
  rw [weightedScore_halfWeight_eq, count]

/-- A cover has the largest possible score at the midpoint of its own probe. -/
theorem cover_halfWeight_peak {B : Finset Triple} {q : ℕ}
    (banks : ∀ i : Fin 3, (B.image (fun row => row i)).card = q)
    (b : ↥B → Bool) (fit : Satisfies b (perfectCNF B)) :
    let w := halfWeight (rankProbe (selectedCoordinates b))
    weightedScore w (point b) = 3*(q:ℝ)/2 ∧
      ∀ a, Satisfies a (perfectCNF B) → weightedScore w (point a) ≤ 3*(q:ℝ)/2 := by
  obtain ⟨legal, value⟩ := rank_cover_probe_value banks b fit
  dsimp only
  constructor
  · rw [weightedScore_halfWeight (banks 0) _ b fit, value]
    ring
  · intro a valid
    rw [weightedScore_halfWeight (banks 0) _ a valid]
    have bound := rank_cover_score_le_top banks legal a valid
    linarith only [bound]

/-- Exact upper bounds at the endpoints give an exact upper bound at every
compressed rank input. A midpoint deficit `δ` becomes a rank deficit `2δ`. -/
theorem rankCoverPeakCertificate_of_halfWeight {B : Finset Triple} {q s : ℕ}
    (C : Circuit ↥B s) {δ : ℝ} (nonnegative : 0 ≤ δ)
    (bottom : eval C (fun _ => 1) C.output ≤ (q:ℝ))
    (certificate : RankCoverPeakCertificate B q (fun w => eval C w C.output) 0)
    (peaks : ∀ b, Satisfies b (perfectCNF B) →
      3*(q:ℝ)/2-δ ≤ eval C (halfWeight (rankProbe (selectedCoordinates b))) C.output) :
    RankCoverPeakCertificate B q (fun w => 2*eval C (halfWeight w) C.output-(q:ℝ)) (2*δ) := by
  constructor
  · intro w legal
    obtain ⟨b, fit, below⟩ := certificate.1 w legal
    have midpoint := eval_halfWeight_le C w C.output
    refine ⟨b, fit, ?_⟩
    linarith only [midpoint, bottom, below, nonnegative]
  · intro b fit
    linarith only [peaks b fit]

/-- A deficit `δ` at a midpoint forces every flow attaining the full peak
to use the shared negative constant at least `4δ` times. -/
theorem minus_use_of_midpoint_deficit {V : Type} [Fintype V] {s : ℕ}
    (C : Circuit V s) (shape : SharedMinusUnit C) (w : V → ℝ) (cap : ∀ v, w v ≤ 2)
    {q δ : ℝ} (peak : 2*q ≤ eval C w C.output)
    (deficit : eval C (halfWeight w) C.output ≤ 3*q/2-δ)
    (z : Flow s) (feasible : Feasible C C.output z)
    (attains : affineEval w (flowPoint C z) = eval C w C.output) :
    4*δ ≤ NewtonFlow.flowPoint (taggedMinusCircuit C) z minusCoordinate := by
  let p : V → ℝ := fun v => flowPoint C z (some v)
  have scoreCap : weightedScore w p ≤ 2*(∑ v, p v) := by
    rw [weightedScore, Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_right (cap v) (flow_slopes_nonneg C C.output z feasible v)
  have high : 2*q ≤ flowPoint C z none+weightedScore w p := peak.trans attains.symm.le
  have mid := flow_sound C C.output z feasible (halfWeight w)
  change flowPoint C z none+weightedScore (halfWeight w) p ≤ _ at mid
  rw [weightedScore_halfWeight_eq] at mid
  have intercept : flowPoint C z none ≤ -(4*δ) := by
    linarith only [scoreCap, high, mid, deficit]
  have positive : 0 ≤ NewtonFlow.flowPoint (taggedMinusCircuit C) z (.inr true) := by
    simp only [NewtonFlow.flowPoint, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_nonneg fun i _ => mul_nonneg (flow_nonneg C C.output z feasible i).1 ?_
    cases gate : (taggedMinusCircuit C).gates i <;>
      simp [NewtonFlow.Circuit.leafExponent, NewtonFlow.Circuit.exponent, gate]
  rw [tagged_bias C shape z] at intercept
  change 4*δ ≤ NewtonFlow.flowPoint (taggedMinusCircuit C) z (.inr false)
  linarith only [intercept, positive]

end PEqualNP.ResolutionCover.ScaledMaxPlus
