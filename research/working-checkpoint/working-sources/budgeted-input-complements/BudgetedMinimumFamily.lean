import RetainedMinimumTransfer

namespace PEqualNP.SparsePartite.Collision

open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfiable)
open PEqualNP.ResolutionCover
open PerfectCover (Triple perfectCNF)
open BinaryWeights (MinimumFactorApproximates complementedInputs)

variable {c : ℕ}

/-- One balanced board handles every complement set within the budget.
Both the binary alphabet and the strictly positive alphabet are fixed by the
board. The latter supports all factors below one plus the retained color gap. -/
theorem budgeted_minimum_family (N : Fin (2*c) → Finset (Fin c)) (m d p h L : ℕ)
    (cPos : 0 < c) (mPos : 0 < m) (hTwo : 2 ≤ h)
    (leftDegree : ∀ i : Fin (2*c),
      (Finset.univ.filter (fun pair : PartPair N => pair.val.1 = i)).card ≤ d)
    (budget : 2*(d*p) ≤ c*(m+1)) (lower : ListLower N m L) :
    let u := collisionPairCount N*m*m
    let uWide := collisionPairCount N*(2*m)*(2*m)
    ∃ (B : Finset Triple) (q : ℕ),
      8*c*m+2*c+uWide ≤ B.card ∧ B.card ≤ 294*2^h*(44*c*m+6*c+8*uWide) ∧
      NoShort h B ∧ (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
      0 < q ∧ q ≤ B.card ∧ (∀ i : Fin 3, (B.image (fun t => t i)).card = q) ∧
      ∀ (bad : Finset ↥B), bad.card ≤ p →
        ∀ (s : ℕ) (C : AffineMonotone.Circuit (↥B ⊕ ↥bad) s) (factor : ℝ),
          let F := fun w => AffineMonotone.eval C (complementedInputs bad w) C.output
          let bound := ScaledMaxPlus.compressionBudget u C.nonlinearGates.card+2*u+2
          (MinimumFactorApproximates B F 0 1 factor → L ≤ bound) ∧
          (factor < 1+((c-c/2 : ℕ) : ℝ) →
            MinimumFactorApproximates B F 1 (q : ℝ) factor → L ≤ bound) := by
  classical
  obtain ⟨B⟩ := sparse_partite_marked_board (pairs N (2*m)) (by omega) (by omega) h hTwo
  have source := list_lower_of_color_separator N m L lower
  have shore : B.q ≤ B.board.card := by rw [← B.balanced 0]; exact Finset.card_image_le
  refine ⟨B.board,B.q,?_,?_,B.girth,B.degree,B.satisfiable,B.qPos,shore,B.balanced,?_⟩
  · have bound := B.lower
    rw [card_test] at bound
    convert bound using 1; ring
  · have bound := B.size
    rw [card_test] at bound
    convert bound using 1; ring
  intro bad few
  let tests := Finset.univ.filter (fun e : Test N (2*m) => B.mark e ∈ bad)
  have count : tests.card ≤ bad.card := by
    let into : ↥tests → ↥bad := fun e => ⟨B.mark e.val, (Finset.mem_filter.mp e.property).2⟩
    have injective : Function.Injective into := by
      intro e t same
      exact Subtype.ext (B.mark.injective (congrArg Subtype.val same))
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective into injective
  obtain ⟨ignored,j,charged,unused⟩ := exists_budgeted_embedding_avoiding_tests N m d tests leftDegree
  have doubled : (m+1)*(2*ignored.card) ≤ (m+1)*c := calc
    _ = 2*((m+1)*ignored.card) := by ring
    _ ≤ 2*(d*tests.card) := Nat.mul_le_mul_left _ charged
    _ ≤ 2*(d*p) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (count.trans few))
    _ ≤ _ := by simpa only [Nat.mul_comm c] using budget
  have cardBound : 2*ignored.card ≤ c := Nat.le_of_mul_le_mul_left doubled (by omega)
  have retainedNat : c-c/2 ≤ c-ignored.card := by omega
  have retainedReal : ((c-c/2 : ℕ) : ℝ) ≤ ((c-ignored.card : ℕ) : ℝ) := by exact_mod_cast retainedNat
  have positive : (0 : ℝ) < ((c-ignored.card : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < c-ignored.card by omega)
  have avoids (e : Test N m) (kept : e.1 ∉ ignored) : B.mark (embedTests N j e) ∉ bad := by
    intro mark
    exact unused e kept (Finset.mem_filter.mpr ⟨Finset.mem_univ _,mark⟩)
  intro _ C factor
  have liftBound (base scale : ℝ) (nonnegative : 0 ≤ scale)
      (gap : factor*(base*(B.q : ℝ)) < base*(B.q : ℝ)+scale*((c-ignored.card : ℕ) : ℝ))
      (approx : MinimumFactorApproximates B.board
        (fun w => AffineMonotone.eval C (complementedInputs bad w) C.output) base scale factor) :
      L ≤ ScaledMaxPlus.compressionBudget (collisionPairCount N*m*m) C.nonlinearGates.card+
        2*(collisionPairCount N*m*m)+2 := by
    have result := source _ (retained_minimum_color_separator B j ignored bad avoids
      C base scale factor mPos cPos nonnegative gap approx)
    simpa only [card_test] using result
  constructor
  · intro approx
    exact liftBound 0 1 (by norm_num) (by simpa using positive) approx
  · intro factorBound approx
    have qPos : (0 : ℝ) < B.q := by exact_mod_cast B.qPos
    have factorGap : factor*(B.q : ℝ) < (1+((c-c/2 : ℕ) : ℝ))*(B.q : ℝ) :=
      mul_lt_mul_of_pos_right factorBound qPos
    have gap : factor*(1*(B.q : ℝ)) < 1*(B.q : ℝ)+(B.q : ℝ)*((c-ignored.card : ℕ) : ℝ) := by
      have gapBound := mul_le_mul_of_nonneg_left retainedReal qPos.le
      linarith only [factorGap, gapBound]
    exact liftBound 1 (B.q : ℝ) qPos.le gap approx

end PEqualNP.SparsePartite.Collision
