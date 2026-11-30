import HammingBandBoundedOptimization
import MatchingSwitchObjective

namespace PEqualNP.ResolutionCover.RationalSimulation.MatchingSwitchObjective

open PEqualNP.MonotoneMatching (Edge)
open PEqualNP.ProofComplexity (Satisfiable)
open MatchingStarCNF (PerfectFlag)
open PerfectCover (Triple perfectCNF)
open Polytope (point weightedScore)
open MinPlus (binaryBoardMinimum binaryBoardMinimum_real_spec)
open scoped BigOperators

variable {D : Finset Triple} {m : ℕ}

/-- An integer edge weight obtained by summing only the rows charged by the mask. -/
def binaryEdgeWeight (O : MatchingSwitchObjective D m) (mask : ↥D → Bool)
    (e : Edge (m+1)) : ℤ :=
  ∑ t : ↥O.core, if mask (O.read t) then O.coef t e else 0

theorem binaryEdgeWeight_cast (O : MatchingSwitchObjective D m) (mask : ↥D → Bool)
    (e : Edge (m+1)) :
    (O.binaryEdgeWeight mask e : ℝ) = integralMatchingWeights O.read O.coef (point mask) e := by
  rw [binaryEdgeWeight, Int.cast_sum, integralMatchingWeights]
  apply Finset.sum_congr rfl
  intro t _
  cases bit : mask (O.read t) <;> simp [point, bit]

theorem binaryEdgeWeight_natAbs_le (O : MatchingSwitchObjective D m) (mask : ↥D → Bool)
    (e : Edge (m+1)) : (O.binaryEdgeWeight mask e).natAbs ≤ D.card*(66*(m+1)^2+1) := by
  have coreCap : O.core.card ≤ D.card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective O.read O.read.injective
  unfold binaryEdgeWeight
  calc
    _ ≤ ∑ t : ↥O.core, (if mask (O.read t) then O.coef t e else 0).natAbs :=
      Int.natAbs_sum_le _ _
    _ ≤ ∑ _t : ↥O.core, (66*(m+1)^2+1) := Finset.sum_le_sum fun t _ => by
      cases bit : mask (O.read t)
      · simp
      · simpa only [bit, ite_true] using O.coef_bound t e
    _ = O.core.card*(66*(m+1)^2+1) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ coreCap

def binaryMatchingScore (O : MatchingSwitchObjective D m) (mask : ↥D → Bool)
    (chosen : Edge (m+1) → Bool) : ℤ :=
  ∑ e : Edge (m+1), if chosen e then O.binaryEdgeWeight mask e else 0

theorem binaryMatchingScore_cast (O : MatchingSwitchObjective D m) (mask : ↥D → Bool)
    (chosen : Edge (m+1) → Bool) :
    (O.binaryMatchingScore mask chosen : ℝ) =
      weightedScore (integralMatchingWeights O.read O.coef (point mask)) (point chosen) := by
  rw [binaryMatchingScore, Int.cast_sum, weightedScore]
  apply Finset.sum_congr rfl
  intro e _
  rw [← O.binaryEdgeWeight_cast mask e]
  cases bit : chosen e <;> simp [point, bit]

private def binaryModeCost (O : MatchingSwitchObjective D m) (mask : ↥D → Bool) : ℕ :=
  ∑ j : Fin 3 × Fin O.copies,
    min (∑ a : Fin O.phaseSize, (mask (O.modeRow (j,false,a))).toNat)
        (∑ a : Fin O.phaseSize, (mask (O.modeRow (j,true,a))).toNat)

/-- Bias, compulsory rows and switch minima are independent of the matching. -/
def binaryOffset (O : MatchingSwitchObjective D m) (mask : ↥D → Bool) : ℤ :=
  (∑ t : ↥O.core, if mask (O.read t) then O.bias t else 0) +
    (∑ t ∈ O.anchors, ((mask t).toNat : ℤ)) +
    (∑ t ∈ O.bridges, ((mask t).toNat : ℤ)) +
    (binaryModeCost O mask : ℤ)

private theorem row_cost_cast (mask : ↥D → Bool) (t : ↥D) :
    ((mask t).toNat : ℝ) = point mask t := by
  cases bit : mask t <;> simp [point, bit]

theorem binaryOffset_cast (O : MatchingSwitchObjective D m) (mask : ↥D → Bool) :
    (O.binaryOffset mask : ℝ) =
      (∑ t : ↥O.core, point mask (O.read t) * (O.bias t : ℝ)) +
        (∑ t ∈ O.anchors, point mask t) + (∑ t ∈ O.bridges, point mask t) +
        switchModeCost O.modeRow (point mask) := by
  have bias (t : ↥O.core) : ((if mask (O.read t) then O.bias t else 0 : ℤ) : ℝ) =
      point mask (O.read t) * (O.bias t : ℝ) := by
    cases bit : mask (O.read t) <;> simp [point, bit]
  have modes : (binaryModeCost O mask : ℝ) = switchModeCost O.modeRow (point mask) := by
    simp only [binaryModeCost, switchModeCost, Nat.cast_sum, Nat.cast_min, row_cost_cast]
  simp only [binaryOffset, Int.cast_add, Int.cast_sum, Int.cast_natCast, bias, row_cost_cast, modes]

/-- The board's canonical binary optimum is an integer offset plus one
minimum-weight perfect matching for the induced integer edge weights. -/
theorem binaryBoardMinimum_eq_matching (O : MatchingSwitchObjective D m)
    (sat : Satisfiable (perfectCNF D)) (mask : ↥D → Bool)
    (chosen : Edge (m+1) → Bool) (fit : PerfectFlag chosen)
    (best : ∀ other, PerfectFlag other → O.binaryMatchingScore mask chosen ≤ O.binaryMatchingScore mask other) :
    (binaryBoardMinimum D sat mask : ℤ) = O.binaryOffset mask + O.binaryMatchingScore mask chosen := by
  have matchingBest (other : Edge (m+1) → Bool) (valid : PerfectFlag other) :
      weightedScore (integralMatchingWeights O.read O.coef (point mask)) (point chosen) ≤
        weightedScore (integralMatchingWeights O.read O.coef (point mask)) (point other) := by
    rw [← O.binaryMatchingScore_cast, ← O.binaryMatchingScore_cast]
    exact_mod_cast best other valid
  obtain ⟨flags, minimizes, value⟩ := O.realizes (point mask) chosen fit matchingBest
  obtain ⟨lower, candidate, candidateFit, candidateValue⟩ := binaryBoardMinimum_real_spec D sat mask
  have optimum : (binaryBoardMinimum D sat mask : ℝ) = weightedScore (point mask) (point flags) := by
    apply le_antisymm (lower flags minimizes.1)
    rw [candidateValue]
    exact minimizes.2 candidate candidateFit
  have objective : (binaryBoardMinimum D sat mask : ℝ) =
      (O.binaryOffset mask : ℝ) + (O.binaryMatchingScore mask chosen : ℝ) := by
    rw [optimum, value, O.binaryOffset_cast, O.binaryMatchingScore_cast]
    ac_rfl
  exact_mod_cast objective

theorem binaryBoardMinimum_threshold_of_matching (O : MatchingSwitchObjective D m)
    (sat : Satisfiable (perfectCNF D)) (mask : ↥D → Bool)
    (chosen : Edge (m+1) → Bool) (fit : PerfectFlag chosen)
    (best : ∀ other, PerfectFlag other → O.binaryMatchingScore mask chosen ≤ O.binaryMatchingScore mask other)
    (k : ℕ) : k+1 ≤ binaryBoardMinimum D sat mask ↔
      ((k+1 : ℕ) : ℤ) ≤ O.binaryOffset mask + O.binaryMatchingScore mask chosen := by
  rw [← O.binaryBoardMinimum_eq_matching sat mask chosen fit best]
  exact Int.ofNat_le.symm

end PEqualNP.ResolutionCover.RationalSimulation.MatchingSwitchObjective
