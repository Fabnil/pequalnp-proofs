import BalancedMidpointScores
import HalfWeightTransport
import CalibratedCoverPeakBound
import StableSetCalibratedBound

namespace PEqualNP.ResolutionCover.ScaledMaxPlus

open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfiable Satisfies)
open BalancedSlice (rankProbe rank_cover_probe_value)
open ConnectedGap (BoardConnected)
open PerfectCover (Triple perfectCNF)
open Polytope (LinearFormulation l1Expansion selectedCoordinates stableSetPolytope weightedScore)
open scoped BigOperators

private theorem halfWeight_three {V : Type} :
    halfWeight (fun _ : V => (3:ℝ)) = fun _ => (2:ℝ) := by
  funext v
  norm_num [halfWeight]

theorem exists_certified_half_weight_transport {B : Finset Triple} {q s : ℕ}
    (C : Circuit ↥B s) (shape : SharedMinusUnit C) {δ : ℝ} (nonneg : 0 ≤ δ)
    (bottom : eval C (fun _ => 1) C.output ≤ (q:ℝ))
    (top : eval C (fun _ => 2) C.output ≤ 2*(q:ℝ))
    (cert : RankCoverPeakCertificate B q (fun w => eval C w C.output) 0)
    (peaks : ∀ b, Satisfies b (perfectCNF B) →
      3*(q:ℝ)/2-δ ≤ eval C (halfWeight (rankProbe (selectedCoordinates b))) C.output) :
    ∃ (t : ℕ) (D : Circuit ↥B t), t ≤ q+2*s+4 ∧ SharedMinusUnit D ∧
      D.maximumGates.card = C.maximumGates.card ∧
      RankCoverPeakCertificate B q (fun w => eval D w D.output) (2*δ) ∧
      eval D (fun _ => 3) D.output ≤ 3*(q:ℝ) := by
  obtain ⟨t,D,size,basis,maxima,reads⟩ := exists_half_weight_transport C shape q
  have value (w : ↥B → ℝ) : eval D w D.output = 2*eval C (halfWeight w) C.output-(q:ℝ) := reads w
  refine ⟨t,D,size,basis,maxima,?_,?_⟩
  · simp only [value]
    exact rankCoverPeakCertificate_of_halfWeight C nonneg bottom cert peaks
  · rw [value, halfWeight_three]
    linarith only [top]

/-- A signed-unit optimizer with correct uniform endpoints must miss a
fractional cover peak, unless it has exponentially many maxima. -/
theorem matching_midpoint_peak_gap_log_girth (n : ℕ) (nPos : 0 < n) :
    ∃ (B : Finset Triple) (q : ℕ),
      n+n*n ≤ B.card ∧ B.card ≤ 2543452160*n^4 ∧
      BoardConnected B ∧ NoShort (B.card.log2/2) B ∧ 3 ≤ q ∧ B.card = 2*q ∧
      (∀ i : Fin 3, (B.image (fun t => t i)).card = q) ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
      ∀ s (C : Circuit ↥B s), SharedMinusUnit C →
        RankCoverPeakCertificate B q (fun w => eval C w C.output) 0 →
        eval C (fun _ => 1) C.output ≤ (q:ℝ) → eval C (fun _ => 2) C.output ≤ 2*(q:ℝ) →
        2*(C.maximumGates.card:ℝ)+1 < (3/2:ℝ)^n →
        ∃ b, Satisfies b (perfectCNF B) ∧
          eval C (halfWeight (rankProbe (selectedCoordinates b))) C.output < 3*(q:ℝ)/2 := by
  obtain ⟨B,q,_,lower,upper,connected,girth,qThree,half,banks,degree,possible,_,_,hard⟩ :=
    matching_calibrated_cover_peaks_log_girth n nPos
  refine ⟨B,q,lower,upper,connected,girth,qThree,half,banks,degree,possible,?_⟩
  intro s C shape cert bottom top small
  by_contra! peaks
  have needed (b : ↥B → Bool) (fit : Satisfies b (perfectCNF B)) :
      3*(q:ℝ)/2-0 ≤ eval C (halfWeight (rankProbe (selectedCoordinates b))) C.output := by
    simpa only [sub_zero] using peaks b fit
  obtain ⟨t,D,_,basis,maxima,transfer,cap⟩ :=
    exists_certified_half_weight_transport C shape (le_refl 0) bottom top cert needed
  rw [mul_zero] at transfer
  have bound := hard t D 3 basis (by norm_num) transfer cap
  exact (not_le_of_gt small) (by simpa only [maxima] using bound)

/-- A lower bound for ℓ₁ relaxations of a sparse stable-set polytope forces
a midpoint deficit on one of the corresponding perfect cover probes. -/
theorem matching_midpoint_stableSet_switch_copy_budget {n d r : ℕ}
    (G : SimpleGraph (Fin n)) (nLarge : 18 ≤ n) (rPos : 0 < r)
    (degree : ∀ u, (G.neighborSet u).ncard ≤ d)
    (sizeGirth : 8*(253*(1+2*d))*n ≤ 2^(2*r)) (A : ℕ) (Apos : 0 < A) :
    ∃ (R : ℕ) (B : Finset Triple) (q : ℕ),
      n*R ≤ B.card ∧ B.card ≤ (253*(1+2*d))*n*R ∧
      r ≤ B.card.log2 ∧ B.card.log2 ≤ 4*r ∧ BoardConnected B ∧ NoShort (B.card.log2/2) B ∧
      3 ≤ q ∧ B.card = 2*q ∧ (∀ i : Fin 3, (B.image (fun t => t i)).card=q) ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
      ∀ k (C : Circuit ↥B k) (E L : ℕ), SharedMinusUnit C →
        RankCoverPeakCertificate B q (fun w => eval C w C.output) 0 →
        eval C (fun _ => 1) C.output ≤ (q:ℝ) → eval C (fun _ => 2) C.output ≤ 2*(q:ℝ) →
        A*(253*(1+2*d))*n*E ≤ B.card →
        (∀ m (P : Set (Fin n → ℝ)), LinearFormulation P m →
          stableSetPolytope G ⊆ P → P ⊆ l1Expansion (stableSetPolytope G) (345/(A:ℝ)) → L ≤ m) →
        2*C.maximumGates.card+2*n+3 < L →
        ∃ b, Satisfies b (perfectCNF B) ∧
          let w := rankProbe (selectedCoordinates b)
          eval C (halfWeight w) C.output < 3*(q:ℝ)/2-(E:ℝ)/2 ∧
          ∀ z : Flow k, Feasible C C.output z → affineEval w (flowPoint C z) = eval C w C.output →
            2*(E:ℝ) < NewtonFlow.flowPoint (taggedMinusCircuit C) z minusCoordinate := by
  obtain ⟨R,B,q,lower,upper,lgLower,lgUpper,connected,girth,qLarge,half,banks,deg,possible,bound⟩ :=
    matching_calibrated_stableSet_switch_copy_budget G nLarge rPos degree sizeGirth A Apos
  refine ⟨R,B,q,lower,upper,lgLower,lgUpper,connected,girth,qLarge,half,banks,deg,possible,?_⟩
  intro k C E L shape cert bottom top budget hard small
  have existsGap : ∃ b, Satisfies b (perfectCNF B) ∧
      eval C (halfWeight (rankProbe (selectedCoordinates b))) C.output < 3*(q:ℝ)/2-(E:ℝ)/2 := by
    by_contra! peaks
    let δ : ℝ := (E:ℝ)/2
    have nonneg : 0 ≤ δ := by dsimp [δ]; positivity
    obtain ⟨t,D,_,basis,maxima,transfer,cap⟩ :=
      exists_certified_half_weight_transport C shape nonneg bottom top cert (by simpa only [δ] using peaks)
    have error : 2*δ ≤ (E:ℝ) := by dsimp [δ]; linarith
    obtain ⟨P,⟨form⟩,inside,outside⟩ :=
      bound t D E (2*δ) basis error transfer (by linarith only [cap, Nat.cast_nonneg (α:=ℝ) E]) budget
    have size := hard _ P form inside outside
    rw [maxima] at size
    exact (not_le_of_gt small) size
  obtain ⟨b, fit, gap⟩ := existsGap
  refine ⟨b, fit, gap, ?_⟩
  let w := rankProbe (selectedCoordinates b)
  have cap (v : ↥B) : w v ≤ 2 := by
    rcases (rank_cover_probe_value banks b fit).1.1 v with val | val <;> norm_num [w, val]
  have peak : 2*(q:ℝ) ≤ eval C w C.output := by simpa only [sub_zero] using cert.2 b fit
  intro z feasible attains
  have usage := minus_use_of_midpoint_deficit C shape w cap peak
    (δ := 3*(q:ℝ)/2-eval C (halfWeight w) C.output) (by linarith) z feasible attains
  change eval C (halfWeight w) C.output < 3*(q:ℝ)/2-(E:ℝ)/2 at gap
  linarith only [usage, gap]

end PEqualNP.ResolutionCover.ScaledMaxPlus
