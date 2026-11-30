import BalancedConnectedExtension
import BalancedWeights

namespace PEqualNP.ResolutionCover.ConnectedGap.FixedCoverExtension

open PEqualNP.ProofComplexity (Satisfies)
open PerfectCover (Triple perfectCNF boardEmbedding)
open BinaryWeights (oneTwoProbe enabled)
open Polytope (point weightedScore)
open scoped BigOperators

variable {B D : Finset Triple}

/-- Copy each old weight and give each new row its fixed weight, two on H and one elsewhere. -/
noncomputable def extendInputWeights (_E : FixedCoverExtension B D) (H : Finset Triple)
    (w : ↥B → ℝ) (t : ↥D) : ℝ := by
  classical
  exact if old : t.val ∈ B then w ⟨t.val,old⟩ else if t.val ∈ H then 2 else 1

@[simp] theorem extendInputWeights_old (E : FixedCoverExtension B D) (H : Finset Triple)
    (w : ↥B → ℝ) (t : ↥B) : E.extendInputWeights H w (boardEmbedding E.included t) = w t := by
  classical
  change (if p : t.val ∈ B then w ⟨t.val,p⟩ else _) = _
  exact dite_eq_left t.property

theorem extendInputWeights_oneTwoProbe {κ : Type} (E : FixedCoverExtension B D) (H : Finset Triple)
    (wires : ↥B → Bool ⊕ κ) (x : κ → Bool) :
    E.extendInputWeights H (oneTwoProbe wires x) = oneTwoProbe (E.probeWires H wires) x := by
  classical
  funext t
  have shape : E.probeWires H wires t =
      (if old : t.val ∈ B then wires ⟨t.val,old⟩ else Sum.inl (decide (t.val ∈ H))) := rfl
  change E.extendInputWeights H (oneTwoProbe wires x) t =
    1 + (if Sum.elim id x (E.probeWires H wires t) then (1:ℝ) else 0)
  rw [shape]
  by_cases old : t.val ∈ B
  · simp only [extendInputWeights,dite_eq_left old]
    rfl
  · by_cases heavy : t.val ∈ H <;>
      norm_num [extendInputWeights,old,heavy]

theorem extendInputWeights_binary (E : FixedCoverExtension B D) (H : Finset Triple)
    (w : ↥B → ℝ) (binary : ∀ t, w t = 1 ∨ w t = 2) :
    ∀ t, E.extendInputWeights H w t = 1 ∨ E.extendInputWeights H w t = 2 := by
  classical
  intro t
  by_cases old : t.val ∈ B
  · simpa only [extendInputWeights,dite_eq_left old] using binary ⟨t.val,old⟩
  · by_cases heavy : t.val ∈ H <;> simp [extendInputWeights,old,heavy]

/-- Equal-sized families with the same coordinate sums retain those sums after padding. -/
theorem extendInputWeights_sum_eq {I : Type*} (E : FixedCoverExtension B D) (H : Finset Triple)
    (w : I → ↥B → ℝ) {r : ℕ} (a b : Fin r → I)
    (same : ∀ t : ↥B, (∑ j, w (a j) t) = ∑ j, w (b j) t) :
    ∀ t : ↥D, (∑ j, E.extendInputWeights H (w (a j)) t) = ∑ j, E.extendInputWeights H (w (b j)) t := by
  classical
  intro t
  by_cases old : t.val ∈ B
  · simpa only [extendInputWeights,dite_eq_left old] using same ⟨t.val,old⟩
  · simp only [extendInputWeights,dite_eq_right old]

private theorem sum_over_old (E : FixedCoverExtension B D) (f : ↥D → ℝ)
    (zero : ∀ t : ↥D, t.val ∉ B → f t = 0) :
    (∑ t : ↥D, f t) = ∑ t : ↥B, f (boardEmbedding E.included t) := by
  classical
  let old : Finset ↥D := Finset.univ.map (boardEmbedding E.included)
  have support : (∑ t ∈ old, f t) = ∑ t : ↥D, f t := by
    apply Finset.sum_subset (Finset.subset_univ old)
    intro t _ outside
    apply zero t
    intro member
    apply outside
    exact Finset.mem_map.mpr ⟨⟨t.val,member⟩,Finset.mem_univ _,Subtype.ext rfl⟩
  exact support.symm.trans (Finset.sum_map _ _ _)

private theorem extendInputWeights_difference (E : FixedCoverExtension B D) (H : Finset Triple)
    (w v : ↥B → ℝ) (g : ↥D → ℝ) :
    (∑ t : ↥D, (E.extendInputWeights H w t-E.extendInputWeights H v t)*g t) =
      ∑ t : ↥B, (w t-v t)*g (boardEmbedding E.included t) := by
  classical
  have zero (t : ↥D) (outside : t.val ∉ B) :
      (E.extendInputWeights H w t-E.extendInputWeights H v t)*g t = 0 := by
    simp [extendInputWeights,outside]
  simpa only [extendInputWeights_old] using
    sum_over_old E (fun t => (E.extendInputWeights H w t-E.extendInputWeights H v t)*g t) zero

private theorem all_one_probe (B : Finset Triple) :
    oneTwoProbe (fun _ : ↥B => (Sum.inl false : Bool ⊕ Unit)) (fun _ => false) = fun _ => 1 := by
  funext t
  norm_num [oneTwoProbe,enabled,point]

/-- The added rows shift a perfect cover's score by a constant independent of the old weights. -/
theorem extendInputWeights_score (E : FixedCoverExtension B D) (H : Finset Triple)
    (w : ↥B → ℝ) (flags : ↥D → Bool) (valid : Satisfies flags (perfectCNF D)) :
    weightedScore (E.extendInputWeights H w) (point flags) =
      weightedScore w (point (E.restrict flags)) + (E.addedScore H : ℝ) := by
  let v : ↥B → ℝ := fun _ => 1
  have base : weightedScore (E.extendInputWeights H v) (point flags) =
      weightedScore v (point (E.restrict flags)) + (E.addedScore H : ℝ) := by
    rw [show v = _ from (all_one_probe B).symm,extendInputWeights_oneTwoProbe]
    exact E.probe_score_extend H _ _ flags valid
  have delta : weightedScore (E.extendInputWeights H w) (point flags) -
      weightedScore (E.extendInputWeights H v) (point flags) =
      weightedScore w (point (E.restrict flags)) - weightedScore v (point (E.restrict flags)) := by
    unfold weightedScore
    simp only [← Finset.sum_sub_distrib,← sub_mul]
    exact extendInputWeights_difference E H w v (point flags)
  linarith only [base,delta]

theorem extendInputWeights_total (E : FixedCoverExtension B D) (H : Finset Triple)
    (sub : H ⊆ D \ B) (w : ↥B → ℝ) :
    (∑ t : ↥D, E.extendInputWeights H w t) =
      (∑ t : ↥B, w t) + ((D.card-B.card : ℕ) : ℝ) + (H.card : ℝ) := by
  let v : ↥B → ℝ := fun _ => 1
  have base : (∑ t : ↥D, E.extendInputWeights H v t) =
      (∑ t : ↥B, v t) + ((D.card-B.card : ℕ) : ℝ) + (H.card : ℝ) := by
    rw [show v = _ from (all_one_probe B).symm,extendInputWeights_oneTwoProbe]
    exact E.probe_sum_extend H sub _ _
  have delta := extendInputWeights_difference E H w v (fun _ => 1)
  simp only [mul_one,Finset.sum_sub_distrib] at delta
  linarith only [base,delta]

theorem balanced_extendInputWeights (E : FixedCoverExtension B D) (H : Finset Triple)
    (sub : H ⊆ D \ B) {b : ℕ} (card : H.card = D.card/2-b) (enough : b ≤ D.card/2)
    (w : ↥B → ℝ) (binary : ∀ t, w t = 1 ∨ w t = 2)
    (total : (∑ t : ↥B, w t) = ((B.card+b : ℕ) : ℝ)) :
    (∀ t, E.extendInputWeights H w t = 1 ∨ E.extendInputWeights H w t = 2) ∧
      (∑ t : ↥D, E.extendInputWeights H w t) = ((D.card+D.card/2 : ℕ) : ℝ) := by
  refine ⟨extendInputWeights_binary E H w binary,?_⟩
  rw [extendInputWeights_total E H sub, total]
  have included := Finset.card_le_card E.included
  have mass : B.card+b+(D.card-B.card)+H.card = D.card+D.card/2 := by omega
  exact_mod_cast mass

end PEqualNP.ResolutionCover.ConnectedGap.FixedCoverExtension

namespace PEqualNP.ResolutionCover.BalancedSlice

open PEqualNP.Outside.L_meta_61145 (NoShort)
open PerfectCover (Triple)
open ConnectedGap

/-- A single connected enlargement and a single set of heavy padding rows serve
all probes with the same original total. -/
theorem exists_balanced_affine_extension (B : Finset Triple) {h : ℕ} (positive : 0 < B.card)
    (spare : HasSpareComponents B) (degree : ∀ i j, (degreeFiber B i j).card ≤ 3) (long : NoShort h B)
    (b : ℕ) (heavy : b ≤ B.card) :
    ∃ (D : Finset Triple) (_E : FixedCoverExtension B D) (H : Finset Triple),
      2*B.card ≤ D.card ∧ D.card ≤ 3*B.card+4 ∧ Even D.card ∧
      BoardConnected D ∧ NoShort h D ∧ (∀ i j, (degreeFiber D i j).card ≤ 3) ∧
      H ⊆ D \ B ∧ H.card = D.card/2-b := by
  obtain ⟨D,⟨E⟩,lower,upper,even,connected,girth,bounded⟩ :=
    exists_balanced_connected_extension B positive spare degree long
  have room : D.card/2-b ≤ (D \ B).card := by
    rw [Finset.card_sdiff_of_subset E.included]
    exact (half_padding_count (T:=B.card) (D:=D.card) lower even heavy).1
  obtain ⟨H,sub,card⟩ := Finset.exists_subset_card_eq room
  exact ⟨D,E,H,lower,upper,even,connected,girth,bounded,sub,card⟩

end PEqualNP.ResolutionCover.BalancedSlice
