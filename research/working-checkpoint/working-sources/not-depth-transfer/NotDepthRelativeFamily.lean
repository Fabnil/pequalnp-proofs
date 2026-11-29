import PinNotDepthBox

namespace PEqualNP.SparsePartite.Collision

open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfiable)
open PEqualNP.ResolutionCover
open PerfectCover (Triple perfectCNF matchingCopies card_matchingCopies
  card_matchingCopies_shore noShort_matchingCopies degree_matchingCopies)
open BinaryWeights (RelativeApproximates copies_satisfiable)

variable {k c m h n r s d : ℕ} {N : Fin k → Finset (Fin c)}

theorem relative_not_depth_band_separator (B : PartiteMarkedBoard (pairs N m) h)
    (ends : Fin (n+1) → Fin (r+1)) (ordered : Monotone ends)
    (C : InternalNot.Circuit ↥(matchingCopies r B.board) s)
    (bits : C.BooleanNots) (cap : Fin d → ℕ) (budget : C.respectsNotDepthBudget cap)
    (enough : (∏ i, (cap i+1)) ≤ n) (η : ℝ)
    (etaNonneg : 0 ≤ η) (cPos : 0 < c) (gap : CopyBandMargin N ends η)
    (approx : RelativeApproximates (matchingCopies r B.board) (fun w => InternalNot.eval C w C.output) η) :
    let u := Fintype.card (Test N m)
    RealColorSeparates (pairs N m) c (ScaledMaxPlus.compressionBudget u C.nonlinearGates.card+1) := by
  let endpoints := copyPrefixWeight B r ∘ ends
  have monotone : Monotone endpoints := (copyPrefixWeight_mono B r).comp ordered
  have binaryAt (j : Fin (n+1)) := bits (endpoints j) (copyPrefixWeight_binary B r (ends j))
  exact relative_not_band_separator_of_pinned B ends ordered C η etaNonneg cPos gap approx
    (InternalNot.exists_pinned_depth_box C endpoints monotone cap budget binaryAt enough)

/-- A fixed board with a lower bound for the specified successive layers of NOT gates. -/
def HasRelativeNotDepthBound (N : Fin (2*c) → Finset (Fin c)) (m h L r : ℕ)
    (cap : Fin d → ℕ) (η : ℝ) : Prop :=
  let u := collisionPairCount N*m*m
  ∃ (B : Finset Triple) (q : ℕ),
    r*(4*c*m+2*c+u) ≤ B.card ∧ B.card ≤ r*(294*2^h*(22*c*m+6*c+8*u)) ∧
    NoShort h B ∧ (∀ i v, (degreeFiber B i v).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
    0 < q ∧ (∀ i : Fin 3, (B.image (fun t => t i)).card = q) ∧
    ∀ (s : ℕ) (C : InternalNot.Circuit ↥B s),
      C.BooleanNots → C.respectsNotDepthBudget cap →
      RelativeApproximates B (fun w => InternalNot.eval C w C.output) η →
      L ≤ ScaledMaxPlus.compressionBudget u C.nonlinearGates.card+1

theorem relative_not_depth_family (N : Fin (2*c) → Finset (Fin c)) (m h L : ℕ)
    (cap : Fin d → ℕ) (ends : Fin (n+1) → Fin (r+1)) (ordered : Monotone ends)
    (enough : (∏ i, (cap i+1)) ≤ n)
    (cPos : 0 < c) (mPos : 0 < m) (rPos : 0 < r) (hTwo : 2 ≤ h)
    (η : ℝ) (etaNonneg : 0 ≤ η) (gap : CopyBandMargin N ends η)
    (lower : ListLower N m L) :
    HasRelativeNotDepthBound N m h L r cap η := by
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
  · intro _ C binaryNots budget approx
    have bound := source _ (relative_not_depth_band_separator B ends ordered C binaryNots cap budget
      enough η etaNonneg cPos gap approx)
    simpa only [card_test] using bound

/-- Single-copy intervals spend the layer product in copies rather than
in bundles, with the corresponding reciprocal error. -/
theorem uniform_not_depth_family (N : Fin (2*c) → Finset (Fin c)) (m h L : ℕ)
    (cap : Fin d → ℕ) (cPos : 0 < c) (mPos : 0 < m) (hTwo : 2 ≤ h)
    (small : collisionPairCount N ≤ 28*c) (lower : ListLower N m L) :
    let r := ∏ i, (cap i+1)
    HasRelativeNotDepthBound N m h L r cap (1/(100*(r : ℝ))) := by
  let r := ∏ i, (cap i+1)
  have positive : 0 < r := by dsimp only [r]; positivity
  exact relative_not_depth_family N m h L cap (fun j : Fin (r+1) => j)
    monotone_id (by rfl) cPos mPos positive hTwo (1/(100*(r : ℝ))) (by positivity)
    (uniform_copy_band_margin N r positive cPos small) lower

/-- Geometric copy groups retain error 1/200 with a layer-dependent copy budget. -/
theorem geometric_not_depth_family (N : Fin (2*c) → Finset (Fin c)) (m h L : ℕ)
    (cap : Fin d → ℕ)
    (cPos : 0 < c) (mPos : 0 < m) (hTwo : 2 ≤ h)
    (small : collisionPairCount N ≤ 28*c) (lower : ListLower N m L) :
    let groups := ∏ i, (cap i+1)
    HasRelativeNotDepthBound N m h L (2^groups-1) cap (1/200) := by
  let groups := ∏ i, (cap i+1)
  have groupsPos : 0 < groups := by dsimp only [groups]; positivity
  have two : 2 ≤ 2^groups := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) groupsPos
  have positive : 0 < 2^groups-1 := by omega
  exact relative_not_depth_family N m h L cap (geometricCopyEnds groups)
    (geometricCopyEnds_mono groups) (by rfl) cPos mPos positive hTwo (1/200) (by norm_num)
    (geometric_copy_band_margin N groups cPos small) lower

/-- A uniform capacity of b in each layer suffices for depth d and at most
b NOT gates overall, with at most 2^((b+1)^d)-1 copies. -/
theorem geometric_bounded_not_depth_family (N : Fin (2*c) → Finset (Fin c))
    (m h L d b : ℕ) (cPos : 0 < c) (mPos : 0 < m) (hTwo : 2 ≤ h)
    (small : collisionPairCount N ≤ 28*c) (lower : ListLower N m L) :
    HasRelativeNotDepthBound N m h L (2^((b+1)^d)-1) (fun _ : Fin d => b) (1/200) := by
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    geometric_not_depth_family N m h L (fun _ : Fin d => b) cPos mPos hTwo small lower

/-- One layer of b possibly internal NOT gates keeps the constant-error
copy budget single exponential in b. -/
theorem parallel_not_relative_family (N : Fin (2*c) → Finset (Fin c)) (m h L b : ℕ)
    (cPos : 0 < c) (mPos : 0 < m) (hTwo : 2 ≤ h)
    (small : collisionPairCount N ≤ 28*c) (lower : ListLower N m L) :
    HasRelativeNotDepthBound N m h L (2^(b+1)-1) (fun _ : Fin 1 => b) (1/200) := by
  simpa only [pow_one] using geometric_bounded_not_depth_family N m h L 1 b cPos mPos hTwo small lower

end PEqualNP.SparsePartite.Collision
