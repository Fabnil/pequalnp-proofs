import NearBalancedMatchingProbe
import BalancedBinaryCost

namespace PEqualNP.ResolutionCover.RationalSimulation

open MinPlus (zeroCosts)
open PerfectCover (Triple)
open Polytope (point weightedScore)
open scoped BigOperators

/-- Change the costs of rows in `S` to zero. -/
noncomputable def allowOnRows {V : Type} (S : Finset V) (allow : V → Bool) (t : V) : Bool := by
  classical
  exact if t ∈ S then true else allow t

def unitCostRows {V : Type} [Fintype V] (allow : V → Bool) : Finset V :=
  Finset.univ.filter fun t => allow t = false

theorem sum_zeroCosts_eq_card_unitCostRows {V : Type} [Fintype V] (allow : V → Bool) :
    (∑ t, zeroCosts allow t) = ((unitCostRows allow).card : ℝ) := by
  classical
  have counts (t : V) : zeroCosts allow t = if allow t = false then (1 : ℝ) else 0 := by
    cases bit : allow t <;> simp [zeroCosts, bit]
  simp_rw [counts]
  rw [← Finset.sum_filter]
  simp [unitCostRows]

theorem sum_zeroCosts_allowOnRows_add_card {V : Type} [Fintype V] (allow : V → Bool)
    (S : Finset V) (charged : ∀ t ∈ S, allow t = false) :
    (∑ t, zeroCosts (allowOnRows S allow) t) + (S.card : ℝ) = ∑ t, zeroCosts allow t := by
  classical
  have subset : S ⊆ unitCostRows allow := by
    intro t member
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, charged t member⟩
  have leaves : unitCostRows (allowOnRows S allow) = unitCostRows allow \ S := by
    ext t
    by_cases member : t ∈ S <;> simp [unitCostRows, allowOnRows, member]
  simp only [sum_zeroCosts_eq_card_unitCostRows, leaves, Finset.card_sdiff_of_subset subset]
  exact_mod_cast Nat.sub_add_cancel (Finset.card_le_card subset)

/-- Removing a charge on an unselected row preserves the score. -/
theorem weightedScore_allowOnRows_of_avoids {V : Type} [Fintype V] (allow flags : V → Bool)
    (S : Finset V) (avoids : ∀ t ∈ S, flags t = false) :
    weightedScore (zeroCosts (allowOnRows S allow)) (point flags) = weightedScore (zeroCosts allow) (point flags) := by
  classical
  unfold weightedScore
  apply Finset.sum_congr rfl
  intro t _
  by_cases member : t ∈ S
  · simp [point, avoids t member]
  · simp [zeroCosts, allowOnRows, member]

theorem upper_binary_cost_excess {D : Finset Triple} {width : ℕ} {allow : ↥D → Bool}
    (inside : UpperBinaryCostBand D width allow) :
    ∃ e : ℕ, e ≤ width ∧ (∑ t, zeroCosts allow t) = ((D.card / 2 + e : ℕ) : ℝ) := by
  unfold UpperBinaryCostBand at inside
  rw [sum_zeroCosts_eq_card_unitCostRows] at inside
  have low : D.card / 2 ≤ (unitCostRows allow).card := by exact_mod_cast inside.1
  have high : (unitCostRows allow).card ≤ D.card / 2 + width := by exact_mod_cast inside.2
  refine ⟨(unitCostRows allow).card - D.card / 2, by omega, ?_⟩
  rw [sum_zeroCosts_eq_card_unitCostRows]
  exact_mod_cast (show (unitCostRows allow).card =
    D.card / 2 + ((unitCostRows allow).card - D.card / 2) from by omega)

/-- Every subset of the charged reserve of the required cardinality repairs
the cost band. If a cover avoids the subset, the repair preserves its cost. -/
theorem exists_balanced_unused_cost_repair {D : Finset Triple} {width : ℕ} (allow : ↥D → Bool)
    (inside : UpperBinaryCostBand D width allow) (U : Finset ↥D)
    (charged : ∀ t ∈ U, allow t = false) (room : width ≤ U.card) :
    ∃ e : ℕ, e ≤ width ∧ (∑ t, zeroCosts allow t) = ((D.card / 2 + e : ℕ) : ℝ) ∧
      (∃ S : Finset ↥D, S ⊆ U ∧ S.card = e) ∧
      ∀ S : Finset ↥D, S ⊆ U → S.card = e →
        BalancedBinaryCost D (zeroCosts (allowOnRows S allow)) ∧
        ∀ flags : ↥D → Bool, (∀ t ∈ S, flags t = false) →
          weightedScore (zeroCosts (allowOnRows S allow)) (point flags) = weightedScore (zeroCosts allow) (point flags) := by
  obtain ⟨e, small, total⟩ := upper_binary_cost_excess inside
  refine ⟨e, small, total, Finset.exists_subset_card_eq (small.trans room), ?_⟩
  intro S subset size
  refine ⟨⟨?_, ?_⟩, fun flags avoids => weightedScore_allowOnRows_of_avoids allow flags S avoids⟩
  · intro t
    cases bit : allowOnRows S allow t <;> simp [zeroCosts, bit]
  · have eq := sum_zeroCosts_allowOnRows_add_card allow S (fun t member => charged t (subset member))
    rw [total, size, Nat.cast_add] at eq
    exact add_right_cancel eq

end PEqualNP.ResolutionCover.RationalSimulation
