import InternalNotRelativeTransfer

namespace PEqualNP.SparsePartite.Collision

open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfiable)
open PEqualNP.ResolutionCover
open PerfectCover (Triple perfectCNF matchingCopies card_matchingCopies
  card_matchingCopies_shore noShort_matchingCopies degree_matchingCopies)
open BinaryWeights (RelativeApproximates copies_satisfiable)

variable {c r n : ℕ}

/-- A fixed board in the family has a lower bound against all circuits with
the stated budget of internal Boolean NOT gates. -/
def HasRelativeNotBound (N : Fin (2*c) → Finset (Fin c)) (m h L b r : ℕ) (η : ℝ) : Prop :=
  let u := collisionPairCount N*m*m
  ∃ (B : Finset Triple) (q : ℕ),
    r*(4*c*m+2*c+u) ≤ B.card ∧ B.card ≤ r*(294*2^h*(22*c*m+6*c+8*u)) ∧
    NoShort h B ∧ (∀ i v, (degreeFiber B i v).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
    0 < q ∧ (∀ i : Fin 3, (B.image (fun t => t i)).card = q) ∧
    ∀ (s : ℕ) (C : InternalNot.Circuit ↥B s),
      C.BooleanNots → C.notGates.card ≤ b →
      RelativeApproximates B (fun w => InternalNot.eval C w C.output) η →
      L ≤ ScaledMaxPlus.compressionBudget u C.nonlinearGates.card+1

theorem relative_not_family (N : Fin (2*c) → Finset (Fin c)) (m h L b : ℕ)
    (ends : Fin (n+1) → Fin (r+1)) (ordered : Monotone ends) (enough : 2^b ≤ n)
    (cPos : 0 < c) (mPos : 0 < m) (rPos : 0 < r) (hTwo : 2 ≤ h)
    (η : ℝ) (etaNonneg : 0 ≤ η) (gap : CopyBandMargin N ends η)
    (lower : ListLower N m L) :
    HasRelativeNotBound N m h L b r η := by
  obtain ⟨B⟩ := sparse_partite_marked_board (pairs N m) (by omega) mPos h hTwo
  let copies := matchingCopies r B.board
  have source := list_lower_of_color_separator N m L lower
  refine ⟨copies,r*B.q,?_,?_,noShort_matchingCopies r B.girth,
    degree_matchingCopies r B.board B.degree,copies_satisfiable r B.board B.satisfiable,
    Nat.mul_pos rPos B.qPos,?_,?_⟩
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
  · intro _ C binaryNots few approx
    have boxes : 2^C.notGates.card ≤ n := (Nat.pow_le_pow_right (by decide) few).trans enough
    have bound := source _ (relative_not_band_separator B ends ordered C binaryNots boxes
      η etaNonneg cPos gap approx)
    simpa only [card_test] using bound

/-- At most b internal NOT gates, using one copy per interval. -/
theorem uniform_relative_not_family (N : Fin (2*c) → Finset (Fin c)) (m h L b : ℕ)
    (cPos : 0 < c) (mPos : 0 < m) (hTwo : 2 ≤ h)
    (small : collisionPairCount N ≤ 28*c) (lower : ListLower N m L) :
    let r := 2^b
    HasRelativeNotBound N m h L b r (1/(100*(r : ℝ))) := by
  let r : ℕ := 2^b
  have positive : 0 < r := by dsimp only [r]; positivity
  exact relative_not_family N m h L b (fun j : Fin (r+1) => j) monotone_id (by rfl)
    cPos mPos positive hTwo (1/(100*(r : ℝ))) (by positivity)
    (uniform_copy_band_margin N r positive cPos small) lower

/-- Geometrically sized intervals maintain constant relative error even as
the permitted number of internal NOT gates grows. -/
theorem geometric_relative_not_family (N : Fin (2*c) → Finset (Fin c)) (m h L b : ℕ)
    (cPos : 0 < c) (mPos : 0 < m) (hTwo : 2 ≤ h)
    (small : collisionPairCount N ≤ 28*c) (lower : ListLower N m L) :
    HasRelativeNotBound N m h L b (2^(2^b)-1) (1/200) := by
  let n : ℕ := 2^b
  have nPos : 0 < n := by dsimp only [n]; positivity
  have two : 2 ≤ 2^n := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) nPos
  have positive : 0 < 2^n-1 := by omega
  exact relative_not_family N m h L b (geometricCopyEnds n) (geometricCopyEnds_mono n) (by rfl)
    cPos mPos positive hTwo (1/200) (by norm_num)
    (geometric_copy_band_margin N n cPos small) lower

end PEqualNP.SparsePartite.Collision
