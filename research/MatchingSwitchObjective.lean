import CoverMinimumDecomposition
import AffineBoardObjectives
import MatchingSwitchAffineBoards
import ProtectedSwitchReservoir

namespace PEqualNP.ResolutionCover.RationalSimulation

open PEqualNP.ProofComplexity (Satisfies)
open PEqualNP.MonotoneMatching (Edge)
open ConnectedGap
open MatchingStarCNF (PerfectFlag PerfectMatchingPolytope)
open PerfectCover (Triple boardEmbedding perfectCNF)
open Polytope (point weightedScore matchingPolytope affinePullbackWeights
  weightedScore_affine_pullback weightedScore_le_on_convexHull)
open scoped BigOperators

noncomputable def integralMatchingWeights {A D : Finset Triple} {m : ℕ}
    (read : ↥A ↪ ↥D) (coef : ↥A → Edge (m+1) → ℤ) (w : ↥D → ℝ) : Edge (m+1) → ℝ :=
  fun e => ∑ t : ↥A, w (read t) * (coef t e : ℝ)

noncomputable def switchModeCost {I V : Type} [Fintype I] {s : ℕ}
    (row : I × Bool × Fin s → V) (w : V → ℝ) : ℝ :=
  ∑ j : I, min (∑ a : Fin s, w (row (j,false,a))) (∑ a : Fin s, w (row (j,true,a)))

/-- Explicit input data for evaluating the minimum using one weighted perfect
matching and independent binary choices. Every matrix entry is fixed by the board. -/
structure MatchingSwitchObjective (D : Finset Triple) (m : ℕ) where
  core : Finset Triple
  read : ↥core ↪ ↥D
  bias : ↥core → ℤ
  coef : ↥core → Edge (m+1) → ℤ
  bias_binary : ∀ t, bias t = 0 ∨ bias t = 1
  coef_bound : ∀ t e, (coef t e).natAbs ≤ 66*(m+1)^2+1
  copies : ℕ
  phaseSize : ℕ
  modeRow : ((Fin 3 × Fin copies) × Bool × Fin phaseSize) ↪ ↥D
  anchors : Finset ↥D
  bridges : Finset ↥D
  realizes : ∀ (w : ↥D → ℝ) (x : Edge (m+1) → Bool), PerfectFlag x →
    (∀ y, PerfectFlag y → weightedScore (integralMatchingWeights read coef w) (point x) ≤
      weightedScore (integralMatchingWeights read coef w) (point y)) →
    ∃ flags, minimizingCover D w flags ∧ weightedScore w (point flags) =
      (∑ t : ↥core, w (read t) * (bias t : ℝ)) +
      weightedScore (integralMatchingWeights read coef w) (point x) +
      (∑ t ∈ anchors, w t) + (∑ t ∈ bridges, w t) + switchModeCost modeRow w

private theorem affine_pullback_integral {A D : Finset Triple} {m : ℕ}
    (L : (Edge (m+1) → ℝ) →ᵃ[ℝ] (↥A → ℝ)) (read : ↥A ↪ ↥D)
    (bias : ↥A → ℤ) (coef : ↥A → Edge (m+1) → ℤ)
    (entries : ∀ x t, L x t = (bias t : ℝ) + ∑ e, (coef t e : ℝ)*x e)
    (w : ↥D → ℝ) : affinePullbackWeights L (w ∘ read) = integralMatchingWeights read coef w := by
  classical
  let _ : DecidableEq (Edge (m+1)) := fun a b => Classical.propDecidable (a=b)
  funext e
  have value (t : ↥A) : L.linear (Pi.single e (1 : ℝ)) t = (coef t e : ℝ) := by
    have translates := congrFun (L.map_vadd (0 : Edge (m+1) → ℝ) (Pi.single e 1)) t
    have atZero : L 0 t = (bias t : ℝ) := by rw [entries]; simp
    have atUnit : L (Pi.single e 1) t = (bias t : ℝ) + (coef t e : ℝ) := by
      rw [entries]
      simp [Pi.single_apply, mul_ite]
    simp only [vadd_eq_add, add_zero, Pi.add_apply, atZero, atUnit] at translates
    linarith only [translates]
  unfold affinePullbackWeights integralMatchingWeights weightedScore
  exact Finset.sum_congr rfl (fun t _ => congrArg (fun a : ℝ => w (read t)*a) (value t))

private theorem matching_minimizingCover {A : Finset Triple} {m : ℕ}
    (L : (Edge (m+1) → ℝ) →ᵃ[ℝ] (↥A → ℝ))
    (image : L '' PerfectMatchingPolytope m = matchingPolytope A)
    (lifts : ∀ x, PerfectFlag x → ∃ b, Satisfies b (perfectCNF A) ∧ L (point x) = point b)
    (w : ↥A → ℝ) (x : Edge (m+1) → Bool) (fit : PerfectFlag x)
    (best : ∀ y, PerfectFlag y → weightedScore (affinePullbackWeights L w) (point x) ≤
      weightedScore (affinePullbackWeights L w) (point y)) :
    ∃ b, minimizingCover A w b ∧ weightedScore w (point b) =
      weightedScore w (L 0) + weightedScore (affinePullbackWeights L w) (point x) := by
  let κ := affinePullbackWeights L w
  obtain ⟨b, bFit, bVal⟩ := lifts x fit
  refine ⟨b, ⟨bFit, ?_⟩, by rw [← bVal, weightedScore_affine_pullback]⟩
  intro other valid
  have inside : point other ∈ matchingPolytope A := subset_convexHull ℝ _ ⟨other,valid,rfl⟩
  rw [← image] at inside
  obtain ⟨y, inPM, read⟩ := inside
  have negate (z : Edge (m+1) → ℝ) : weightedScore (fun e => -κ e) z = -weightedScore κ z := by
    simp only [weightedScore, neg_mul, Finset.sum_neg_distrib]
  have bound : weightedScore (fun e => -κ e) y ≤ weightedScore (fun e => -κ e) (point x) :=
    weightedScore_le_on_convexHull (fun e => -κ e) (fun z hz => by
      obtain ⟨⟨q,hq⟩,rfl⟩ := hz
      rw [negate, negate]
      exact neg_le_neg (best q hq)) inPM
  rw [negate, negate] at bound
  rw [← bVal, ← read, weightedScore_affine_pullback L w (point x), weightedScore_affine_pullback L w y]
  exact add_le_add le_rfl (show weightedScore κ (point x) ≤ weightedScore κ y from neg_le_neg_iff.mp bound)

/-- The fixed rows and switches introduced for connectivity and cost balance
leave a minimum that can be evaluated by one weighted matching. -/
theorem connected_matching_switch_objective {A B D : Finset Triple} {m n r : ℕ}
    (R : ProtectedSwitchReservoir n r) (E : FixedCoverExtension A B)
    (C : FixedCoverExtension (B ∪ offsetBoard (fresh B) R.board) D)
    (L : (Edge (m+1) → ℝ) →ᵃ[ℝ] (↥A → ℝ))
    (image : L '' PerfectMatchingPolytope m = matchingPolytope A)
    (lifts : ∀ x, PerfectFlag x → ∃ b, Satisfies b (perfectCNF A) ∧ L (point x) = point b)
    (bias : ↥A → ℤ) (coef : ↥A → Edge (m+1) → ℤ)
    (biasBound : ∀ t, bias t = 0 ∨ bias t = 1) (coefBound : ∀ t e, (coef t e).natAbs ≤ 66*(m+1)^2+1)
    (entries : ∀ x t, L x t = (bias t : ℝ) + ∑ e, (coef t e : ℝ)*x e) :
    Nonempty (MatchingSwitchObjective D m) := by
  classical
  let shifted := offsetRows (fresh B) R.board
  let unionToD := boardEmbedding C.included
  let baseToUnion : ↥B ↪ ↥(B ∪ offsetBoard (fresh B) R.board) := boardEmbedding Finset.subset_union_left
  let padToUnion : ↥(offsetBoard (fresh B) R.board) ↪ ↥(B ∪ offsetBoard (fresh B) R.board) :=
    boardEmbedding Finset.subset_union_right
  let inputRows := ((boardEmbedding E.included).trans baseToUnion).trans unionToD
  let modeRows := (((R.row.toEmbedding.trans (boardEmbedding R.extension.included)).trans
    shifted.toEmbedding).trans padToUnion).trans unionToD
  let anchors := E.selectedAddedRows.map (baseToUnion.trans unionToD)
  have padOff : R.extension.selectedAddedRows = ∅ := by
    ext t
    simp [FixedCoverExtension.selectedAddedRows, R.off]
  refine ⟨⟨A,inputRows,bias,coef,biasBound,coefBound,R.copies,R.s,modeRows,anchors,
    C.selectedAddedRows,?_⟩⟩
  intro w x xFit xBest
  let wUnion := w ∘ unionToD
  let wBase := wUnion ∘ baseToUnion
  let wShift := wUnion ∘ padToUnion
  let wPad := wShift ∘ shifted
  have pull := affine_pullback_integral L inputRows bias coef entries w
  obtain ⟨baseFlags,good,baseValue⟩ := matching_minimizingCover L image lifts (w ∘ inputRows)
    x xFit (by rw [pull]; exact xBest)
  have anchored := E.extend_minimizingCover wBase (flags := baseFlags) good
  obtain ⟨padFlags,padGood,padValue⟩ :=
    minimum_cover_of_modes R.row R.cover_modes (wPad ∘ boardEmbedding R.extension.included)
  have padded := R.extension.extend_minimizingCover wPad padGood
  have shiftedBest := minimizingCover_offsetBoard (fresh B) wShift padded.1
  obtain ⟨flags,valid,unionValue⟩ := minimizingCover_union (separated_offsetBoard B R.board)
    wUnion anchored.1 shiftedBest.1
  have final := C.extend_minimizingCover w valid
  refine ⟨C.extend flags,final.1,?_⟩
  have biasValue : weightedScore (w ∘ inputRows) (L 0) = ∑ t : ↥A, w (inputRows t) * (bias t : ℝ) := by
    apply Finset.sum_congr rfl
    intro t _
    rw [entries]
    simp
  have anchorValue : (∑ t ∈ E.selectedAddedRows, wBase t) = ∑ t ∈ anchors, w t := by
    rw [Finset.sum_map]
    rfl
  have modeValue : weightedScore (wPad ∘ boardEmbedding R.extension.included) (point padFlags) =
      switchModeCost modeRows w := padValue
  rw [final.2, unionValue, shiftedBest.2, padded.2, padOff, Finset.sum_empty, add_zero,
    anchored.2, anchorValue, modeValue]
  change weightedScore (w ∘ inputRows) (point baseFlags) + _ + _ + _ = _
  rw [baseValue, biasValue, pull]
  ring

end PEqualNP.ResolutionCover.RationalSimulation
