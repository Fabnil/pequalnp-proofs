import QuantizedPins
import OneComplementPrecision

namespace PEqualNP.ResolutionCover.InternalNot

variable {V : Type} {s d : ℕ}

/-- Each complement has a finite range on binary weights. A layer spends
one unit for each level of a complement above its least level. -/
def Circuit.QuantizedNegations (C : Circuit V s) (cap : Fin d → ℕ) : Prop :=
  ∃ levels : Fin s → Finset ℝ, C.respectsLevelBudget levels cap ∧
    ∀ w, BinaryInput w → ∀ g ∈ C.notGates, eval C w g ∈ levels g

theorem quantized_negations_of_single (C : Circuit V s) (gate : Fin s)
    (sole : C.notGates = {gate}) (allowed : Finset ℝ) (K : ℕ)
    (few : allowed.card ≤ K) (atGate : ∀ w, BinaryInput w → eval C w gate ∈ allowed) :
    C.QuantizedNegations (fun _ : Fin 1 => K-1) := by
  classical
  refine ⟨fun _ => allowed, ⟨?_,?_⟩, ?_⟩
  · intro g _
    have bound := wireNotDepth_le_notCount C g
    simpa only [sole, Finset.card_singleton] using bound
  · intro i
    simp only [Finset.sum_const, nsmul_eq_mul]
    calc
      _ ≤ 1*(allowed.card-1) := by
        apply Nat.mul_le_mul_right
        exact (Finset.card_filter_le _ _).trans (by rw [sole, Finset.card_singleton])
      _ ≤ _ := by rw [Nat.one_mul]; exact Nat.sub_le_sub_right few 1
  · intro w binary g neg
    have unique : g = gate := by simpa only [sole, Finset.mem_singleton] using neg
    simpa only [unique] using atGate w binary

end PEqualNP.ResolutionCover.InternalNot

namespace PEqualNP.SparsePartite.Collision

open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfiable)
open PEqualNP.ResolutionCover
open PerfectCover (Triple perfectCNF matchingCopies card_matchingCopies
  card_matchingCopies_shore noShort_matchingCopies degree_matchingCopies)
open BinaryWeights (RelativeApproximates copies_satisfiable)

variable {k c m h n r s d : ℕ} {N : Fin k → Finset (Fin c)}

theorem relative_quantized_band_separator (B : PartiteMarkedBoard (pairs N m) h)
    (ends : Fin (n+1) → Fin (r+1)) (ordered : Monotone ends)
    (C : InternalNot.Circuit ↥(matchingCopies r B.board) s)
    (cap : Fin d → ℕ) (quantized : C.QuantizedNegations cap)
    (enough : (∏ i, (cap i+1)) ≤ n) (η : ℝ) (etaNonneg : 0 ≤ η)
    (cPos : 0 < c) (gap : CopyBandMargin N ends η)
    (approx : RelativeApproximates (matchingCopies r B.board) (fun w => InternalNot.eval C w C.output) η) :
    let u := Fintype.card (Test N m)
    RealColorSeparates (pairs N m) c (ScaledMaxPlus.compressionBudget u C.nonlinearGates.card+1) := by
  obtain ⟨levels, budget, allowed⟩ := quantized
  let endpoints := copyPrefixWeight B r ∘ ends
  have monotone : Monotone endpoints := (copyPrefixWeight_mono B r).comp ordered
  have allowedAt (j : Fin (n+1)) := allowed (endpoints j) (copyPrefixWeight_binary B r (ends j))
  exact relative_not_band_separator_of_pinned B ends ordered C η etaNonneg cPos gap approx
    (InternalNot.exists_pinned_quantized_box C endpoints monotone levels cap budget allowedAt enough)

def HasRelativeQuantizedBound (N : Fin (2*c) → Finset (Fin c)) (m h L r : ℕ)
    (cap : Fin d → ℕ) (η : ℝ) : Prop :=
  let u := collisionPairCount N*m*m
  ∃ (B : Finset Triple) (q : ℕ),
    r*(4*c*m+2*c+u) ≤ B.card ∧ B.card ≤ r*(294*2^h*(22*c*m+6*c+8*u)) ∧
    NoShort h B ∧ (∀ i v, (degreeFiber B i v).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
    0 < q ∧ (∀ i : Fin 3, (B.image (fun t => t i)).card = q) ∧
    ∀ (s : ℕ) (C : InternalNot.Circuit ↥B s),
      C.QuantizedNegations cap →
      RelativeApproximates B (fun w => InternalNot.eval C w C.output) η →
      L ≤ ScaledMaxPlus.compressionBudget u C.nonlinearGates.card+1

theorem relative_quantized_family (N : Fin (2*c) → Finset (Fin c)) (m h L : ℕ)
    (cap : Fin d → ℕ) (ends : Fin (n+1) → Fin (r+1)) (ordered : Monotone ends)
    (enough : (∏ i, (cap i+1)) ≤ n)
    (cPos : 0 < c) (mPos : 0 < m) (rPos : 0 < r) (hTwo : 2 ≤ h)
    (η : ℝ) (etaNonneg : 0 ≤ η) (gap : CopyBandMargin N ends η)
    (lower : ListLower N m L) :
    HasRelativeQuantizedBound N m h L r cap η := by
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
  · intro _ C quantized approx
    have bound := source _ (relative_quantized_band_separator B ends ordered C cap quantized
      enough η etaNonneg cPos gap approx)
    simpa only [card_test] using bound

/-- Single-copy intervals spend the layer product directly in copies. -/
theorem uniform_quantized_family (N : Fin (2*c) → Finset (Fin c)) (m h L : ℕ)
    (cap : Fin d → ℕ) (cPos : 0 < c) (mPos : 0 < m) (hTwo : 2 ≤ h)
    (small : collisionPairCount N ≤ 28*c) (lower : ListLower N m L) :
    let copies := ∏ i, (cap i+1)
    HasRelativeQuantizedBound N m h L copies cap (1/(100*(copies : ℝ))) := by
  let copies := ∏ i, (cap i+1)
  have positive : 0 < copies := by dsimp only [copies]; positivity
  exact relative_quantized_family N m h L cap (fun j : Fin (copies+1) => j)
    monotone_id (by rfl) cPos mPos positive hTwo (1/(100*(copies : ℝ))) (by positivity)
    (uniform_copy_band_margin N copies positive cPos small) lower

/-- Geometric intervals retain constant error for finite-valued complements. -/
theorem geometric_quantized_family (N : Fin (2*c) → Finset (Fin c)) (m h L : ℕ)
    (cap : Fin d → ℕ) (cPos : 0 < c) (mPos : 0 < m) (hTwo : 2 ≤ h)
    (small : collisionPairCount N ≤ 28*c) (lower : ListLower N m L) :
    let groups := ∏ i, (cap i+1)
    HasRelativeQuantizedBound N m h L (2^groups-1) cap (1/200) := by
  let groups := ∏ i, (cap i+1)
  have groupsPos : 0 < groups := by dsimp only [groups]; positivity
  have two : 2 ≤ 2^groups := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) groupsPos
  have positive : 0 < 2^groups-1 := by omega
  exact relative_quantized_family N m h L cap (geometricCopyEnds groups)
    (geometricCopyEnds_mono groups) (by rfl) cPos mPos positive hTwo (1/200) (by norm_num)
    (geometric_copy_band_margin N groups cPos small) lower

theorem single_quantized_relative_family (N : Fin (2*c) → Finset (Fin c)) (m h L K : ℕ)
    (levelsPos : 0 < K) (cPos : 0 < c) (mPos : 0 < m) (hTwo : 2 ≤ h)
    (small : collisionPairCount N ≤ 28*c) (lower : ListLower N m L) :
    HasRelativeQuantizedBound N m h L (2^K-1) (fun _ : Fin 1 => K-1) (1/200) := by
  have width : K-1+1 = K := Nat.sub_add_cancel levelsPos
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one, width] using
    geometric_quantized_family N m h L (fun _ : Fin 1 => K-1) cPos mPos hTwo small lower

theorem single_uniform_quantized_family (N : Fin (2*c) → Finset (Fin c)) (m h L K : ℕ)
    (levelsPos : 0 < K) (cPos : 0 < c) (mPos : 0 < m) (hTwo : 2 ≤ h)
    (small : collisionPairCount N ≤ 28*c) (lower : ListLower N m L) :
    HasRelativeQuantizedBound N m h L K (fun _ : Fin 1 => K-1) (1/(100*(K : ℝ))) := by
  have width : K-1+1 = K := Nat.sub_add_cancel levelsPos
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one, width] using
    uniform_quantized_family N m h L (fun _ : Fin 1 => K-1) cPos mPos hTwo small lower

end PEqualNP.SparsePartite.Collision
