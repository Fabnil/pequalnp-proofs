import ScaledPositiveTransfer

namespace PEqualNP.SparsePartite.Collision

open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfiable)
open PEqualNP.ResolutionCover
open PerfectCover (Triple perfectCNF matchingCopies card_matchingCopies
  card_matchingCopies_shore noShort_matchingCopies degree_matchingCopies)
open BinaryWeights (TwoPositiveWeights RelativeApproximatesOn copies_satisfiable)

variable {c : ℕ}

/-- A fixed board and a known second weight for each row. The lower
bound already holds for the independent two-choice weight vectors. -/
def HasScaledPositiveBound (N : Fin (2*c) → Finset (Fin c)) (m h L r : ℕ) : Prop :=
  let u := collisionPairCount N*m*m
  ∃ (B : Finset Triple) (q : ℕ) (span : ↥B → ℕ),
    r*(4*c*m+2*c+u) ≤ B.card ∧ B.card ≤ r*(294*2^h*(22*c*m+6*c+8*u)) ∧
    NoShort h B ∧ (∀ i v, (degreeFiber B i v).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
    0 < q ∧ (∀ i : Fin 3, (B.image (fun t => t i)).card = q) ∧
    (∀ t, 0 < span t ∧ 1+span t ≤ 1+B.card*2^r) ∧
    ∀ (s : ℕ) (C : InternalNot.Circuit ↥B s),
      C.IntervalBudget (TwoPositiveWeights span) r →
      RelativeApproximatesOn B (TwoPositiveWeights span) (fun w => InternalNot.eval C w C.output) (1/200) →
      L ≤ ScaledMaxPlus.compressionBudget u C.nonlinearGates.card+2*u+2

theorem scaled_positive_family (N : Fin (2*c) → Finset (Fin c)) (m h L r : ℕ)
    (rPos : 0 < r) (cPos : 0 < c) (mPos : 0 < m) (hTwo : 2 ≤ h)
    (small : collisionPairCount N ≤ 28*c) (lower : ListLower N m L) :
    HasScaledPositiveBound N m h L r := by
  obtain ⟨B⟩ := sparse_partite_marked_board (pairs N m) (by omega) mPos h hTwo
  let copies := matchingCopies r B.board
  have source := list_lower_of_color_separator N m L lower
  have qLe : B.q ≤ B.board.card := by rw [← B.balanced 0]; exact Finset.card_image_le
  have baseLe : r*B.q ≤ copies.card := by
    change _ ≤ (matchingCopies r B.board).card
    rw [card_matchingCopies]
    exact Nat.mul_le_mul_left r qLe
  refine ⟨copies,r*B.q,positiveSpan B r,?_,?_,noShort_matchingCopies r B.girth,
    degree_matchingCopies r B.board B.degree,copies_satisfiable r B.board B.satisfiable,
    Nat.mul_pos rPos B.qPos,?_,?_,?_⟩
  · change _ ≤ (matchingCopies r B.board).card
    rw [card_matchingCopies]
    apply Nat.mul_le_mul_left
    simpa only [card_test, ← Nat.mul_assoc] using B.lower
  · change (matchingCopies r B.board).card ≤ _
    rw [card_matchingCopies]
    apply Nat.mul_le_mul_left
    simpa only [card_test, ← Nat.mul_assoc] using B.size
  · intro i
    change ((matchingCopies r B.board).image (fun t => t i)).card = r*B.q
    rw [card_matchingCopies_shore, B.balanced i]
  · intro t
    let j := ((PerfectCover.copyRows r B.board).symm t).1
    change 0 < positiveCopyScale (r*B.q) j ∧ 1+positiveCopyScale (r*B.q) j ≤ _
    exact ⟨positiveCopyScale_pos _ _ (Nat.mul_pos rPos B.qPos),
      Nat.add_le_add_left ((positiveCopyScale_le _ _).trans (Nat.mul_le_mul_right _ baseLe)) 1⟩
  · intro _ C budget approx
    have result := source _ (scaled_positive_separator B rPos C
      (TwoPositiveWeights (positiveSpan B r)) (positivePrefixWeight_levels B r)
      (positiveActiveWeight_levels B r) budget cPos small approx)
    simpa only [card_test] using result

end PEqualNP.SparsePartite.Collision
