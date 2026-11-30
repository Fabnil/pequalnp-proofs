import DiagonalScaleMatchingLowerBound
import MinimumColorGapMatching

/-!
# Arbitrary finite approximation factors for minimum-weight perfect 3DM

One fixed board supports the whole family of approximation factors. A
geometric sequence of positive diagonal weights leaves a constant interval
for all finite-range complement gates. Specializing to that interval
outputs the minimum on the two-level penalty weights.
-/

namespace PEqualNP.ResolutionCover.BinaryWeights

open PEqualNP.ProofComplexity (Satisfies)
open PerfectCover (Triple perfectCNF)
open Polytope (point weightedScore)

/-- A one-sided factor approximation on a specified weight domain. -/
def MinimumFactorApproximatesOn (B : Finset Triple) (legal : (↥B → ℝ) → Prop)
    (F : (↥B → ℝ) → ℝ) (factor : ℝ) : Prop :=
  ∀ w, legal w →
    (∀ b, Satisfies b (perfectCNF B) → F w ≤ factor*weightedScore w (point b)) ∧
    ∃ b, Satisfies b (perfectCNF B) ∧ weightedScore w (point b) ≤ F w

end PEqualNP.ResolutionCover.BinaryWeights

namespace PEqualNP.SparsePartite.Collision

open PEqualNP.ResolutionCover
open BinaryWeights (MinimumFactorApproximates MinimumFactorApproximatesOn PositiveUnitWeights PositiveUnitDiagonal)

noncomputable def weightScale (radix : ℝ) (r j : ℕ) : ℝ := radix^j/radix^r

private theorem weightScale_pos {radix : ℝ} (radixPos : 0 < radix) (r j : ℕ) :
    0 < weightScale radix r j :=
  div_pos (pow_pos radixPos _) (pow_pos radixPos _)

private theorem weightScale_mono {radix : ℝ} (radixOne : 1 ≤ radix) (r : ℕ) :
    Monotone (weightScale radix r) := by
  intro i j le
  exact div_le_div_of_nonneg_right (pow_le_pow_right₀ radixOne le)
    (pow_nonneg (zero_le_one.trans radixOne) _)

private theorem weightScale_le_one {radix : ℝ} (radixOne : 1 ≤ radix) {r j : ℕ}
    (le : j ≤ r) : weightScale radix r j ≤ 1 :=
  (div_le_one (pow_pos (zero_lt_one.trans_le radixOne) _)).mpr (pow_le_pow_right₀ radixOne le)

private theorem weightScale_succ (radix : ℝ) (r j : ℕ) :
    weightScale radix r (j+1) = weightScale radix r j * radix := by
  unfold weightScale
  rw [pow_succ, div_mul_eq_mul_div]

private noncomputable def minimumEndpoints {V : Type} (radix : ℝ) (r : ℕ)
    (i : Fin (r+1)) : V → ℝ := fun _ => weightScale radix r i.val

private theorem minimumEndpoints_mono {V : Type} {radix : ℝ} (radixOne : 1 ≤ radix) (r : ℕ) :
    Monotone (minimumEndpoints (V := V) radix r) :=
  fun _ _ le _ => weightScale_mono radixOne r le

private theorem minimumEndpoints_legal {V : Type} {radix : ℝ} (radixOne : 1 ≤ radix)
    (r : ℕ) (i : Fin (r+1)) : PositiveUnitDiagonal (minimumEndpoints (V := V) radix r i) :=
  ⟨weightScale radix r i.val, weightScale_pos (zero_lt_one.trans_le radixOne) _ _,
    weightScale_le_one radixOne (Nat.lt_succ_iff.mp i.isLt), fun _ => rfl⟩

variable {c m h s : ℕ} {N : Fin (2*c) → Finset (Fin c)}

/-- Freeze all complement outputs on one interval and reuse the two-level
minimum penalty reduction at its positive scale. -/
theorem arbitrary_factor_minimum_separator (B : PartiteMarkedBoard (pairs N m) h)
    (C : InternalNot.Circuit ↥B.board s) (finite : C.FiniteNotRangeOn PositiveUnitDiagonal)
    (factor : ℝ) (factorOne : 1 ≤ factor) (cPos : 0 < c)
    (approx : MinimumFactorApproximatesOn B.board PositiveUnitWeights
      (fun w => InternalNot.eval C w C.output) factor) :
    let u := Fintype.card (Test N m)
    RealColorSeparates (pairs N m) c (ScaledMaxPlus.compressionBudget u C.nonlinearGates.card+2*u+2) := by
  let penalty := factor*(B.q : ℝ)
  let radix := 1+penalty
  have qPos : (0 : ℝ) < B.q := by exact_mod_cast B.qPos
  have penaltyPos : 0 < penalty := mul_pos (zero_lt_one.trans_le factorOne) qPos
  have radixOne : 1 ≤ radix := by dsimp only [radix]; linarith only [penaltyPos]
  obtain ⟨r,budget⟩ := InternalNot.exists_interval_budget_of_finite_range C PositiveUnitDiagonal finite
  obtain ⟨j,D,counts,output,pinned⟩ := InternalNot.exists_pinned_legal_box C PositiveUnitDiagonal budget
    (minimumEndpoints radix r) (minimumEndpoints_mono radixOne r) (minimumEndpoints_legal radixOne r)
  let base := weightScale radix r j.val
  let scale := base*penalty
  have basePos : 0 < base := weightScale_pos (zero_lt_one.trans_le radixOne) _ _
  have scaleNonneg : 0 ≤ scale := mul_nonneg basePos.le penaltyPos.le
  have nextScale : weightScale radix r (j.val+1) = base+scale := by
    rw [weightScale_succ]
    change base*(1+penalty) = base+base*penalty
    ring
  have twoLevels : MinimumFactorApproximates B.board (fun w => AffineMonotone.eval D w D.output)
      base scale factor := by
    intro w levels
    have lower : minimumEndpoints radix r j.castSucc ≤ w := by
      intro t
      change base ≤ w t
      rcases levels t with fixed | increased
      · exact fixed.symm.le
      · rw [increased]
        linarith only [scaleNonneg]
    have upper : w ≤ minimumEndpoints radix r j.succ := by
      intro t
      change w t ≤ weightScale radix r (j.val+1)
      rw [nextScale]
      rcases levels t with fixed | increased
      · rw [fixed]
        linarith only [scaleNonneg]
      · exact increased.le
    have legal : PositiveUnitWeights w := by
      intro t
      exact ⟨basePos.trans_le (lower t), (upper t).trans (weightScale_le_one radixOne j.isLt)⟩
    dsimp only
    rw [pinned w lower upper D.output, output]
    exact approx w legal
  have gap : factor*(base*(B.q : ℝ)) < base*(B.q : ℝ)+scale*CliqueValue.colorDeficit (2*c) c := by
    rw [balanced_color_deficit cPos]
    have cOne : (1 : ℝ) ≤ c := by exact_mod_cast cPos
    have below : scale ≤ scale*(c : ℝ) := by
      simpa only [mul_one] using (mul_le_mul_of_nonneg_left cOne scaleNonneg)
    have same : factor*(base*(B.q : ℝ)) = scale := by dsimp only [scale, penalty]; ring
    rw [same]
    linarith only [below, mul_pos basePos qPos]
  simpa only [counts] using minimum_color_separator B D base scale factor scaleNonneg cPos gap twoLevels

end PEqualNP.SparsePartite.Collision

namespace PEqualNP.SparsePartite.Collision

open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfiable)
open PEqualNP.ResolutionCover
open PerfectCover (Triple perfectCNF)
open BinaryWeights (MinimumFactorApproximatesOn PositiveUnitDiagonal PositiveUnitWeights)

variable {c : ℕ}

/-- For the same board, any finite factor and any finite list of complement
gates with finite diagonal ranges inherit the source separator lower bound. -/
theorem arbitrary_factor_minimum_family (N : Fin (2*c) → Finset (Fin c)) (m h L : ℕ)
    (cPos : 0 < c) (mPos : 0 < m) (hTwo : 2 ≤ h) (lower : ListLower N m L) :
    let u := collisionPairCount N*m*m
    ∃ (B : Finset Triple) (q : ℕ),
      4*c*m+2*c+u ≤ B.card ∧ B.card ≤ 294*2^h*(22*c*m+6*c+8*u) ∧
      NoShort h B ∧ (∀ i v, (degreeFiber B i v).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
      0 < q ∧ (∀ i : Fin 3, (B.image (fun t => t i)).card = q) ∧
      ∀ (factor : ℝ), 1 ≤ factor → ∀ (s : ℕ) (C : InternalNot.Circuit ↥B s),
        C.FiniteNotRangeOn PositiveUnitDiagonal →
        MinimumFactorApproximatesOn B PositiveUnitWeights (fun w => InternalNot.eval C w C.output) factor →
        L ≤ ScaledMaxPlus.compressionBudget u C.nonlinearGates.card+2*u+2 := by
  obtain ⟨B⟩ := sparse_partite_marked_board (pairs N m) (by omega) mPos h hTwo
  have source := list_lower_of_color_separator N m L lower
  refine ⟨B.board,B.q,?_,?_,B.girth,B.degree,B.satisfiable,B.qPos,B.balanced,?_⟩
  · simpa only [card_test, ← Nat.mul_assoc] using B.lower
  · simpa only [card_test, ← Nat.mul_assoc] using B.size
  · intro factor factorOne s C finite approx
    simpa only [card_test] using
      source _ (arbitrary_factor_minimum_separator B C finite factor factorOne cPos approx)

end PEqualNP.SparsePartite.Collision
