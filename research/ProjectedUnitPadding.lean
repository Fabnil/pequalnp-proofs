import BalancedLiteralPaddingScores
import CliquePositiveCostCore

namespace PEqualNP.ResolutionCover.RationalSimulation

open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfies Satisfiable)
open BinaryWeights (enabled)
open ConnectedGap
open MinPlus (zeroCosts)
open PerfectCover (Triple boardEmbedding perfectCNF)
open Polytope (point weightedScore)
open scoped BigOperators

/-- Extend a coordinate projection by a fixed cost of one on `S` and zero
on the other new rows. -/
noncomputable def extendCostWires {A B : Finset Triple} {V : Type}
    (σ : ↥A → Bool ⊕ V) (S : Finset Triple) (t : ↥B) : Bool ⊕ V :=
  if old : t.val ∈ A then σ ⟨t.val, old⟩ else .inl (decide (t.val ∉ S))

theorem extendCostWires_reads {A B : Finset Triple} {V : Type} (included : A ⊆ B)
    (σ : ↥A → Bool ⊕ V) (S : Finset Triple) (X : V → Bool) (t : ↥A) :
    enabled (extendCostWires (B := B) σ S) X (boardEmbedding included t) = enabled σ X t := by
  simp [enabled, extendCostWires, show (boardEmbedding included t).val = t.val from rfl, t.property]

theorem extendCostWires_default {A B : Finset Triple} {V : Type} (σ : ↥A → Bool ⊕ V)
    (S : Finset Triple) (X : V → Bool) (t : ↥B) (fresh : t.val ∉ A) (free : t.val ∉ S) :
    enabled (extendCostWires σ S) X t = true := by
  simp [enabled, extendCostWires, fresh, free]

private theorem extendCostWires_cost {A B : Finset Triple} {V : Type} (σ : ↥A → Bool ⊕ V)
    (S : Finset Triple) (X : V → Bool) (t : ↥B) (fresh : t.val ∉ A) :
    zeroCosts (enabled (extendCostWires σ S) X) t = if t.val ∈ S then 1 else 0 := by
  by_cases hit : t.val ∈ S <;> simp [zeroCosts, enabled, extendCostWires, fresh, hit]

theorem extendCostWires_sum {A B : Finset Triple} {V : Type} (included : A ⊆ B)
    (σ : ↥A → Bool ⊕ V) (S : Finset Triple) (outside : S ⊆ B \ A) (X : V → Bool) :
    (∑ t : ↥B, zeroCosts (enabled (extendCostWires σ S) X) t) =
      (∑ t : ↥A, zeroCosts (enabled σ X) t) + S.card := by
  let y : ↥B → Bool := enabled (extendCostWires σ S) X
  have extra : (∑ t ∈ Finset.univ.filter (fun t : ↥B => t.val ∉ A), zeroCosts y t) = (S.card : ℝ) := by
    calc
      _ = ∑ t : ↥B, (if t.val ∈ S then 1 else 0 : ℝ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases fresh : t.val ∉ A
        · simp only [fresh, y]
          exact extendCostWires_cost σ S X t fresh
        · have no : t.val ∉ S := fun hit => fresh (Finset.mem_sdiff.mp (outside hit)).2
          simp [fresh, no]
      _ = ∑ t ∈ B, (if t ∈ S then 1 else 0 : ℝ) :=
        Finset.sum_coe_sort B (fun t => if t ∈ S then (1 : ℝ) else 0)
      _ = _ := by
        rw [← Finset.sum_filter]
        have sub : S ⊆ B := fun t mem => (Finset.mem_sdiff.mp (outside mem)).1
        have filterEq : B.filter (· ∈ S) = S := by
          ext t
          simp only [Finset.mem_filter]
          exact ⟨And.right, fun hit => ⟨sub hit, hit⟩⟩
        rw [filterEq]
        simp
  have split := literal_score_split included (enabled σ X) y (extendCostWires_reads included σ S X)
    (fun _ => true)
  simpa only [weightedScore, point, Function.comp_apply, ite_true, mul_one, extra] using split

/-- Any number of isolated rows can be added with total mandatory cost one.
The original row weights remain coordinate projections of the same input. -/
theorem exists_anchored_cost_wires {A : Finset Triple} {V : Type} {h : ℕ}
    (z : ℕ) (σ : ↥A → Bool ⊕ V) (girth : NoShort h A) (spare : HasSpareComponents A)
    (degree : ∀ i j, (degreeFiber A i j).card ≤ 3) :
    ∃ (B : Finset Triple) (τ : ↥B → Bool ⊕ V) (E : FixedCoverExtension A B),
      B.card = A.card+z+1 ∧ NoShort h B ∧ HasSpareComponents B ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧
      (∀ X, (∑ t : ↥B, zeroCosts (enabled τ X) t) = (∑ t : ↥A, zeroCosts (enabled σ X) t)+1) ∧
      ∀ X flags, Satisfies flags (perfectCNF B) → weightedScore (zeroCosts (enabled τ X)) (point flags) =
        weightedScore (zeroCosts (enabled σ X)) (point (E.restrict flags))+1 := by
  classical
  let B := padBoard A (z+1)
  let E : FixedCoverExtension A B :=
    FixedCoverExtension.isolated (old_subset_padBoard A (z+1)) (padBoard_added_isolated A (z+1))
  let anchor : ↥B := ⟨forcedRow A 0, paddingRow_mem A (z+1) ⟨0,Nat.succ_pos z⟩⟩
  let S : Finset Triple := {anchor.val}
  let τ : ↥B → Bool ⊕ V := extendCostWires σ S
  have absent : anchor.val ∉ A := forcedRow_not_mem A 0
  have outside : S ⊆ B \ A := by
    intro t hit
    obtain rfl := Finset.mem_singleton.mp hit
    exact Finset.mem_sdiff.mpr ⟨anchor.property,absent⟩
  have selected : anchor ∈ E.selectedAddedRows :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,absent,rfl⟩
  refine ⟨B,τ,E,by simpa only [Nat.add_assoc] using padBoard_card A (z+1),
    padBoard_noShort A (z+1) girth,spare_padBoard (z+1) spare,padBoard_degree A (z+1) degree,?_,?_⟩
  · intro X
    simpa only [S, Finset.card_singleton, Nat.cast_one] using extendCostWires_sum E.included σ S outside X
  · intro X flags valid
    have reads : zeroCosts (enabled τ X) ∘ boardEmbedding E.included = zeroCosts (enabled σ X) := by
      funext t
      simp only [Function.comp_apply, zeroCosts, τ, extendCostWires_reads]
    have extras : (∑ t ∈ E.selectedAddedRows, zeroCosts (enabled τ X) t) = 1 := by
      calc
        _ = ∑ t ∈ E.selectedAddedRows, (if t = anchor then 1 else 0 : ℝ) := by
          apply Finset.sum_congr rfl
          intro t mem
          simpa only [S, Finset.mem_singleton, Subtype.ext_iff] using
            extendCostWires_cost σ S X t (Finset.mem_filter.mp mem).2.1
        _ = _ := by
          rw [← Finset.sum_filter]
          have onlyAnchor : E.selectedAddedRows.filter (· = anchor) = {anchor} := by
            ext t
            simp only [Finset.mem_filter, Finset.mem_singleton]
            exact ⟨And.right, fun eq => ⟨eq.symm ▸ selected, eq⟩⟩
          simp [onlyAnchor]
    rw [E.score_eq_old_add_selectedAddedRows _ flags valid, reads, extras]

end PEqualNP.ResolutionCover.RationalSimulation
