import FixedCoverExtension

namespace PEqualNP.ResolutionCover.ConnectedGap.FixedCoverExtension

open PEqualNP.ProofComplexity (Satisfies)
open PerfectCover (Triple perfectCNF boardEmbedding)
open BinaryWeights (oneTwoProbe enabled)
open Polytope (point weightedScore)
open scoped BigOperators

variable {B D : Finset Triple} {κ : Type}

private noncomputable def boardValue {α : Type} (B : Finset Triple)
    (old : ↥B → α) (added : Triple → α) (t : Triple) : α := by
  classical
  exact if member : t ∈ B then old ⟨t,member⟩ else added t

private theorem sum_boardValue {α : Type} [AddCommMonoid α] (included : B ⊆ D)
    (old : ↥B → α) (added : Triple → α) :
    (∑ t : ↥D, boardValue B old added t.val) =
      (∑ t : ↥B, old t) + ∑ t ∈ D \ B, added t := by
  classical
  have original : (∑ t ∈ B, boardValue B old added t) = ∑ t : ↥B, old t := by
    rw [← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl (fun t _ => by simp [boardValue, t.property])
  have padding : (∑ t ∈ D \ B, boardValue B old added t) = ∑ t ∈ D \ B, added t := by
    exact Finset.sum_congr rfl (fun t member => by
      simp [boardValue, (Finset.mem_sdiff.mp member).2])
  calc
    _ = ∑ t ∈ D, boardValue B old added t := Finset.sum_coe_sort _ _
    _ = (∑ t ∈ D \ B, boardValue B old added t) + ∑ t ∈ B, boardValue B old added t :=
      (Finset.sum_sdiff included).symm
    _ = _ := by rw [original, padding, add_comm]

/-- Preserve the old input wiring and assign the heavy weight to the new rows in `H`. -/
noncomputable def probeWires (_E : FixedCoverExtension B D) (H : Finset Triple)
    (wires : ↥B → Bool ⊕ κ) (t : ↥D) : Bool ⊕ κ := by
  classical
  exact boardValue B wires (fun u => .inl (decide (u ∈ H))) t.val

private noncomputable def paddingWeight (H : Finset Triple) (t : Triple) : ℕ := by
  classical
  exact if t ∈ H then 2 else 1

private theorem probe_value_old (E : FixedCoverExtension B D) (H : Finset Triple)
    (wires : ↥B → Bool ⊕ κ) (x : κ → Bool) (t : ↥D) (old : t.val ∈ B) :
    oneTwoProbe (E.probeWires H wires) x t = oneTwoProbe wires x ⟨t.val,old⟩ := by
  simp only [oneTwoProbe, point, enabled, probeWires, boardValue, dite_eq_left old]
  rfl

private theorem probe_value_added (E : FixedCoverExtension B D) (H : Finset Triple)
    (wires : ↥B → Bool ⊕ κ) (x : κ → Bool) (t : ↥D) (outside : t.val ∉ B) :
    oneTwoProbe (E.probeWires H wires) x t = (paddingWeight H t.val : ℝ) := by
  classical
  by_cases heavy : t.val ∈ H <;>
    norm_num [oneTwoProbe, point, enabled, probeWires, boardValue, outside, paddingWeight, heavy]

private noncomputable def addedContribution (E : FixedCoverExtension B D)
    (H : Finset Triple) (t : Triple) : ℕ := by
  classical
  exact if member : t ∈ D then if E.fixed ⟨t,member⟩ then paddingWeight H t else 0 else 0

/-- Contribution of selected padding rows. This depends only on the extension and `H`. -/
noncomputable def addedScore (E : FixedCoverExtension B D) (H : Finset Triple) : ℕ :=
  ∑ t ∈ D \ B, addedContribution E H t

theorem addedScore_le (E : FixedCoverExtension B D) (H : Finset Triple) :
    E.addedScore H ≤ 2*(D.card-B.card) := by
  classical
  unfold addedScore
  calc
    _ ≤ ∑ _t ∈ D \ B, (2 : ℕ) := by
      apply Finset.sum_le_sum
      intro t member
      have present := (Finset.mem_sdiff.mp member).1
      rw [addedContribution, dite_eq_left present]
      split
      · unfold paddingWeight
        split <;> decide
      · decide
    _ = _ := by simp [Finset.card_sdiff_of_subset E.included, Nat.mul_comm]

theorem probe_score_extend (E : FixedCoverExtension B D) (H : Finset Triple)
    (wires : ↥B → Bool ⊕ κ) (x : κ → Bool) (flags : ↥D → Bool)
    (valid : Satisfies flags (perfectCNF D)) :
    weightedScore (oneTwoProbe (E.probeWires H wires) x) (point flags) =
      weightedScore (oneTwoProbe wires x) (point (E.restrict flags)) + (E.addedScore H : ℝ) := by
  classical
  let oldTerm (t : ↥B) : ℝ := oneTwoProbe wires x t * point (E.restrict flags) t
  let paddingTerm (t : Triple) : ℝ := addedContribution E H t
  have contribution (t : ↥D) :
      oneTwoProbe (E.probeWires H wires) x t * point flags t =
        boardValue B oldTerm paddingTerm t.val := by
    by_cases old : t.val ∈ B
    · have same : boardEmbedding E.included (⟨t.val,old⟩ : ↥B) = t := Subtype.ext rfl
      have flag : E.restrict flags ⟨t.val,old⟩ = flags t := congrArg flags same
      simp only [boardValue, dite_eq_left old, oldTerm, probe_value_old E H wires x t old,
        point, flag]
    · have flag := ((E.covers_iff flags).mp valid).2 t old
      rw [boardValue, dite_eq_right old, probe_value_added E H wires x t old, point, flag]
      simp only [paddingTerm, addedContribution, dite_eq_left t.property]
      change (paddingWeight H t.val : ℝ) * (if E.fixed t then 1 else 0) =
        ((if E.fixed t then paddingWeight H t.val else 0 : ℕ) : ℝ)
      cases E.fixed t <;> simp
  unfold weightedScore
  calc
    _ = ∑ t : ↥D, boardValue B oldTerm paddingTerm t.val :=
      Finset.sum_congr rfl (fun t _ => contribution t)
    _ = (∑ t : ↥B, oldTerm t) + ∑ t ∈ D \ B, paddingTerm t :=
      sum_boardValue E.included oldTerm paddingTerm
    _ = _ := by simp only [oldTerm, paddingTerm, addedScore, Nat.cast_sum]

private theorem padding_weight_sum (E : FixedCoverExtension B D) (H : Finset Triple)
    (sub : H ⊆ D \ B) :
    (∑ t ∈ D \ B, (paddingWeight H t : ℝ)) = ((D.card-B.card : ℕ) : ℝ) + (H.card : ℝ) := by
  classical
  have weight (t : Triple) : (paddingWeight H t : ℝ) = 1 + (if t ∈ H then 1 else 0) := by
    by_cases heavy : t ∈ H <;> norm_num [paddingWeight, heavy]
  have filter_eq : (D \ B).filter (fun t => t ∈ H) = H := by
    ext t
    exact Finset.mem_filter.trans ⟨And.right,fun h => ⟨sub h,h⟩⟩
  simp_rw [weight, Finset.sum_add_distrib]
  rw [← Finset.sum_filter, filter_eq]
  simp [Finset.card_sdiff_of_subset E.included]

theorem probe_sum_extend (E : FixedCoverExtension B D) (H : Finset Triple)
    (sub : H ⊆ D \ B) (wires : ↥B → Bool ⊕ κ) (x : κ → Bool) :
    (∑ t : ↥D, oneTwoProbe (E.probeWires H wires) x t) =
      (∑ t : ↥B, oneTwoProbe wires x t) + ((D.card-B.card : ℕ) : ℝ) + (H.card : ℝ) := by
  classical
  let pad (t : Triple) : ℝ := paddingWeight H t
  have value (t : ↥D) : oneTwoProbe (E.probeWires H wires) x t =
      boardValue B (oneTwoProbe wires x) pad t.val := by
    by_cases old : t.val ∈ B
    · rw [boardValue, dite_eq_left old, probe_value_old E H wires x t old]
    · rw [boardValue, dite_eq_right old, probe_value_added E H wires x t old]
  calc
    _ = ∑ t : ↥D, boardValue B (oneTwoProbe wires x) pad t.val :=
      Finset.sum_congr rfl (fun t _ => value t)
    _ = (∑ t : ↥B, oneTwoProbe wires x t) + ∑ t ∈ D \ B, pad t :=
      sum_boardValue E.included (oneTwoProbe wires x) pad
    _ = _ := by rw [show (∑ t ∈ D \ B, pad t) = _ from padding_weight_sum E H sub, add_assoc]

end PEqualNP.ResolutionCover.ConnectedGap.FixedCoverExtension
