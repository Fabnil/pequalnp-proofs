import BalancedMinPlusBooleanLift
import MatchingBinaryCostProjection
import MinPlusZeroTest

namespace PEqualNP.ResolutionCover.MatchingStarCNF

open PEqualNP.MetaComplexity (HasCircuitSize)
open MinPlus (MonotoneDecides)
open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfiable Satisfies)
open ConnectedGap (BoardConnected)
open PerfectCover (Triple perfectCNF)
open Polytope (matchingPolytope point readCoordinates weightedScore)
open RationalSimulation (ExactBalancedCost boardThresholdBit exists_min_plus_of_boolean_thresholds)

/-- The minimum is attained and is correct for every zero-one cost vector. -/
def ExactBinaryCost (B : Finset Triple) (F : (↥B → ℝ) → ℝ) : Prop :=
  ∀ allowed : ↥B → Bool,
    (∀ flags, Satisfies flags (perfectCNF B) → F (MinPlus.zeroCosts allowed) ≤
      weightedScore (MinPlus.zeroCosts allowed) (point flags)) ∧
    ∃ flags, Satisfies flags (perfectCNF B) ∧ F (MinPlus.zeroCosts allowed) =
      weightedScore (MinPlus.zeroCosts allowed) (point flags)

theorem weightedScore_zeroCosts_eq_zero_iff {B : Finset Triple} (allowed flags : ↥B → Bool) :
    weightedScore (MinPlus.zeroCosts allowed) (point flags) = 0 ↔
      ∀ t, flags t = true → allowed t = true := by
  have nonneg (t : ↥B) : 0 ≤ MinPlus.zeroCosts allowed t * point flags t := by
    cases h : allowed t <;> cases h' : flags t <;> norm_num [MinPlus.zeroCosts, point, h, h']
  rw [weightedScore, Finset.sum_eq_zero_iff_of_nonneg (fun t _ => nonneg t)]
  constructor
  · intro zero t picked
    have term := zero t (Finset.mem_univ t)
    cases h : allowed t <;> simp [MinPlus.zeroCosts, point, picked, h] at term ⊢
  · intro permitted t _
    cases h : flags t with
    | false => simp [point, h]
    | true => simp [MinPlus.zeroCosts, permitted t h]

theorem exactBinaryCost_eq_zero_iff {B : Finset Triple} {F : (↥B → ℝ) → ℝ}
    (exactness : ExactBinaryCost B F) (allowed : ↥B → Bool) :
    F (MinPlus.zeroCosts allowed) = 0 ↔
      ∃ flags, Satisfies flags (perfectCNF B) ∧ ∀ t, flags t = true → allowed t = true := by
  obtain ⟨lower, flags, cover, value⟩ := exactness allowed
  constructor
  · intro zero
    exact ⟨flags, cover, (weightedScore_zeroCosts_eq_zero_iff allowed flags).mp (value.symm.trans zero)⟩
  · rintro ⟨b, valid, permitted⟩
    have bound := lower b valid
    rw [(weightedScore_zeroCosts_eq_zero_iff allowed b).mpr permitted] at bound
    have nonneg : 0 ≤ weightedScore (MinPlus.zeroCosts allowed) (point flags) := by
      apply Finset.sum_nonneg
      intro t _
      cases h : allowed t <;> cases h' : flags t <;> norm_num [MinPlus.zeroCosts, point, h, h']
    exact le_antisymm bound (value.symm ▸ nonneg)

/-- Perfect matching on graphs whose possible edges are enumerated by a `Fin` type. -/
def MatchingDecision (m : ℕ) (X : Fin (Fintype.card (Edge (m+1))) → Bool) : Prop :=
  ∃ x : Edge (m+1) → Bool, PerfectFlag x ∧
    ∀ e, x e = true → X (Fintype.equivFin (Edge (m+1)) e) = true

/-- Detecting a cover of cost zero on the full binary cube suffices for this lower bound. -/
def DetectsBinaryZero (B : Finset Triple) (F : (↥B → ℝ) → ℝ) : Prop :=
  ∀ allowed : ↥B → Bool, F (MinPlus.zeroCosts allowed) = 0 ↔
    ∃ flags, Satisfies flags (perfectCNF B) ∧ ∀ t, flags t = true → allowed t = true

theorem monotone_matching_of_binary_min_plus_zero_test {m s : ℕ} {B : Finset Triple}
    (tap : Edge (m+1) ↪ ↥B)
    (projects : readCoordinates tap '' matchingPolytope B = PerfectMatchingPolytope m)
    (C : MinPlus.Circuit ↥B s) (zeroTest : DetectsBinaryZero B (fun x => C.eval x C.output)) :
    MonotoneDecides s (MatchingDecision m) := by
  obtain ⟨D, fit, monotone, correct⟩ := MinPlus.monotone_decides_zero C (matchingWires tap)
  exact ⟨D, fit, monotone, fun X => (correct X).trans
    ((zeroTest _).trans (matching_cover_allowed_iff tap projects X))⟩

theorem monotone_matching_of_exact_binary_min_plus {m s : ℕ} {B : Finset Triple}
    (tap : Edge (m+1) ↪ ↥B)
    (projects : readCoordinates tap '' matchingPolytope B = PerfectMatchingPolytope m)
    (C : MinPlus.Circuit ↥B s) (exactness : ExactBinaryCost B (fun x => C.eval x C.output)) :
    MonotoneDecides s (MatchingDecision m) :=
  monotone_matching_of_binary_min_plus_zero_test tap projects C (exactBinaryCost_eq_zero_iff exactness)

/-- On the same family, Boolean threshold algorithms give a small optimizer on the balanced
layer, whereas a monotone matching lower bound applies to exact computation on the whole cube. -/
theorem matching_board_binary_min_plus_separation (m : ℕ) (even : Even (m+1)) (L : ℕ)
    (hard : ∀ s, MonotoneDecides s (MatchingDecision m) → L ≤ s) :
    ∃ (B : Finset Triple) (q : ℕ)
      (A : (Edge (m+1) → ℝ) →ᵃ[ℝ] (↥B → ℝ)),
      B.card ≤ (22184*262144)*(m+1)^4 ∧ BoardConnected B ∧ NoShort (B.card.log2/2) B ∧
      3 ≤ q ∧ B.card = 2*q ∧ (∀ i : Fin 3, (B.image (fun t => t i)).card = q) ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
      A '' PerfectMatchingPolytope m = matchingPolytope B ∧
      (∀ h : ℕ, (∀ k : Fin (2*q), HasCircuitSize (Fintype.card ↥B) (boardThresholdBit B k.val) h) →
        ∃ (s : ℕ) (C : MinPlus.Circuit ↥B s),
          s ≤ 20*B.card*(ExplicitReal.TopCappedRails.budget B.card+8*h+3)+25*B.card+67 ∧
          C.BoundedConstants q ∧ ExactBalancedCost B (fun x => C.eval x C.output)) ∧
      ∀ s (C : MinPlus.Circuit ↥B s), DetectsBinaryZero B (fun x => C.eval x C.output) → L ≤ s := by
  obtain ⟨B, q, A, tap, cap, connected, girth, big, half, shores, degree, possible, injective,
    affine, projects, _⟩ := matching_affine_switch_half_board m even
  refine ⟨B, q, A, cap, connected, girth, big, half, shores, degree, possible, affine, ?_, ?_⟩
  · intro h small
    have balanced : Even B.card := ⟨q, by omega⟩
    obtain ⟨s, C, budget, bounded, exactness⟩ :=
      exists_min_plus_of_boolean_thresholds B balanced possible h (by
        change ∀ k : Fin (2 * (B.image (fun t => t 0)).card),
          HasCircuitSize (Fintype.card ↥B) (boardThresholdBit B k.val) h
        rw [shores 0]
        exact small)
    change C.BoundedConstants (B.image (fun t => t 0)).card at bounded
    rw [shores 0] at bounded
    exact ⟨s, C, budget, bounded, exactness⟩
  · intro s C zeroTest
    exact hard s (monotone_matching_of_binary_min_plus_zero_test ⟨tap, injective⟩ projects C zeroTest)

end PEqualNP.ResolutionCover.MatchingStarCNF
