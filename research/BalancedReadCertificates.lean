import BalancedAffineLowerBound
import BalancedWeightRepair

namespace PEqualNP.ResolutionCover.BalancedSlice

open PEqualNP.ProofComplexity (Satisfies)
open PerfectCover (Triple perfectCNF)
open Polytope (point weightedScore)
open scoped BigOperators

noncomputable def raisedWeights {V : Type*} [Fintype V] (low w : V → ℝ) : Finset V := by
  classical
  exact Finset.univ.filter fun v => low v=1 ∧ w v=2

/-- A weight decrease cannot raise a cover score. Each increase on binary
weights raises it by at most one. -/
theorem weightedScore_le_add_raisedWeights {V : Type} [Fintype V] (low w : V → ℝ)
    (rangeL : ∀ v, low v=1 ∨ low v=2) (rangeW : ∀ v, w v=1 ∨ w v=2)
    (flags : V → Bool) :
    weightedScore w (point flags) ≤ weightedScore low (point flags) + (raisedWeights low w).card := by
  classical
  let added (v : V) : ℝ := if low v=1 ∧ w v=2 then 1 else 0
  have score (v : V) : w v * point flags v ≤ low v * point flags v + added v := by
    rcases rangeL v with a|a <;> rcases rangeW v with b|b <;> cases hf : flags v <;>
      norm_num [added,a,b,point,hf]
  have count : (∑ v, added v) = (raisedWeights low w).card := by
    unfold added raisedWeights
    rw [← Finset.sum_filter]
    simp
  calc
    weightedScore w (point flags) ≤ ∑ v, (low v * point flags v + added v) :=
      Finset.sum_le_sum fun v _ => score v
    _ = _ := by rw [Finset.sum_add_distrib, count]; rfl

/-- A set of coordinates that prevents the estimate from decreasing at a
high input must be large if a same-rank input has a lower support value. -/
theorem card_one_sided_read_certificate_ge {B : Finset Triple} {F : (↥B → ℝ) → ℝ} {ε : ℝ}
    (approx : ApproximatesBalanced B F ε) {high low : ↥B → ℝ}
    (highOn : BalancedInput B high) (lowOn : BalancedInput B low) {a b : ℝ}
    (above : ∃ flags, Satisfies flags (perfectCNF B) ∧ a≤weightedScore high (point flags))
    (below : ∀ flags, Satisfies flags (perfectCNF B) → weightedScore low (point flags)≤b)
    (S : Finset ↥B)
    (preserves : ∀ w, BalancedInput B w → (∀ t∈S, w t=high t) → F high≤F w) :
    a-b-2*ε ≤ (S.card:ℝ) := by
  classical
  obtain ⟨w,binary,total,repaired,changes⟩ := exists_repaired_binary_weights high low S highOn.1 lowOn.1
    (highOn.2.trans lowOn.2.symm)
  have onLayer : BalancedInput B w := ⟨binary,total.trans lowOn.2⟩
  have retained := preserves w onLayer repaired
  obtain ⟨highFlags,highFit,highScore⟩ := above
  have upper := (approx high highOn).1 highFlags highFit
  obtain ⟨lowFlags,lowFit,approxLow⟩ := (approx w onLayer).2
  have witness := below lowFlags lowFit
  have changes_real : ((raisedWeights low w).card:ℝ) ≤ S.card := by
    exact_mod_cast (show (raisedWeights low w).card≤S.card from changes)
  have change_score := weightedScore_le_add_raisedWeights low w lowOn.1 binary lowFlags
  linarith only [retained, highScore, upper, approxLow, witness, changes_real, change_score]

/-- In particular, any set fixing the estimated value must obey this bound. -/
theorem card_read_certificate_ge {B : Finset Triple} {F : (↥B → ℝ) → ℝ} {ε : ℝ}
    (approx : ApproximatesBalanced B F ε) {high low : ↥B → ℝ}
    (highOn : BalancedInput B high) (lowOn : BalancedInput B low) {a b : ℝ}
    (above : ∃ flags, Satisfies flags (perfectCNF B) ∧ a≤weightedScore high (point flags))
    (below : ∀ flags, Satisfies flags (perfectCNF B) → weightedScore low (point flags)≤b)
    (S : Finset ↥B)
    (determines : ∀ w, BalancedInput B w → (∀ t∈S, w t=high t) → F w=F high) :
    a-b-2*ε ≤ (S.card:ℝ) :=
  card_one_sided_read_certificate_ge approx highOn lowOn above below S
    (fun w balanced agrees => (determines w balanced agrees).symm.le)

end PEqualNP.ResolutionCover.BalancedSlice
