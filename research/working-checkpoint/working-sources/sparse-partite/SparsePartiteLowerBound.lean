import SparsePartiteFormula
import MarkedWeightBoard
import MarkedBoardHardness

namespace PEqualNP.SparsePartite

open PEqualNP.ProofComplexity (Satisfiable)
open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ResolutionCover
open PEqualNP.ResolutionCover.PerfectCover (Triple perfectCNF matchingCopies card_matchingCopies
  card_matchingCopies_shore noShort_matchingCopies degree_matchingCopies)
open PEqualNP.ResolutionCover.BinaryWeights (enabled FullyEnabled Approximates marked_weight_board
  copies_satisfiable marked_board_hardness)

variable {k m : ℕ} {U : Type} [Fintype U]

/-- A balanced high-girth board whose size is linear in the number of partite
vertices and variable edge tests before inserting the girth switches. -/
theorem sparse_partite_weight_board (pairs : TestPairs k m U) (kPos : 0 < k) (mPos : 0 < m)
    (h : ℕ) (hTwo : 2 ≤ h) :
    ∃ (B : Finset Triple) (w : ↥B → Bool ⊕ U) (q : ℕ),
      2*k*m+k+Fintype.card U ≤ B.card ∧
      B.card ≤ 294*2^h*(11*k*m+3*k+8*Fintype.card U) ∧ NoShort h B ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧ 0 < q ∧
      (∀ i : Fin 3, (B.image (fun t => t i)).card = q) ∧
      ∀ x, FullyEnabled B (enabled w x) ↔ Feasible pairs x := by
  have all : Feasible pairs (fun _ => true) := ⟨fun _ => ⟨0,mPos⟩, fun _ _ _ => rfl⟩
  obtain ⟨α, valid, _⟩ := (source_with_marks_iff pairs (fun _ => true)).mpr all
  have positive : 0 < Fintype.card (Var k m U) := by
    rw [variable_count]
    omega
  obtain ⟨B,w,q,lower,upper,long,degree,sat,qPos,balanced,reads⟩ :=
    marked_weight_board (formula pairs) (markedVariable k m U) positive ⟨α,valid⟩ h hTwo
  rw [variable_count] at lower
  rw [slot_count pairs] at upper
  exact ⟨B,w,q,lower,upper,long,degree,sat,qPos,balanced,
    fun x => (reads x).trans (source_with_marks_iff pairs x)⟩

/-- The sparse restricted clique bound transfers to binary additive 3DM
optimization, including the number of maxima with signed constants. -/
theorem sparse_partite_binary_lower_bound (pairs : TestPairs k m U) (kPos : 0 < k) (mPos : 0 < m)
    (h r : ℕ) (hTwo : 2 ≤ h) (rPos : 0 < r) (ε : ℝ) (gap : 2*ε < (r : ℝ)) (L : ℕ)
    (hard : ∀ s, MonotoneRealDecides U s (decision pairs) → L ≤ s) :
    ∃ (B : Finset Triple) (q : ℕ),
      r*(2*k*m+k+Fintype.card U) ≤ B.card ∧
      B.card ≤ r*(294*2^h*(11*k*m+3*k+8*Fintype.card U)) ∧ NoShort h B ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧ 0 < q ∧
      (∀ i : Fin 3, (B.image (fun t => t i)).card = q) ∧
      (∀ s (C : MonotoneReal.Circuit ↥B s), Approximates B (fun w => C.eval w C.output) ε → L ≤ s+1) ∧
      (∀ s (C : ScaledMaxPlus.Circuit ↥B s), ScaledMaxPlus.ApproximatesBinaryOptimization B C ε →
        L ≤ 2*(C.maximumGates.card+1)*(B.card+C.maximumGates.card+1)+1) := by
  obtain ⟨B,w,q,lower,upper,long,degree,sat,qPos,balanced,reads⟩ :=
    sparse_partite_weight_board pairs kPos mPos h hTwo
  let A := matchingCopies r B
  have card : A.card = r*B.card := card_matchingCopies r B
  have sides (i : Fin 3) : (A.image (fun t => t i)).card = r*q := by
    change ((matchingCopies r B).image (fun t => t i)).card = r*q
    rw [card_matchingCopies_shore r B i, balanced i]
  have conclusion := marked_board_hardness B q (balanced 0) w (decision pairs)
    (fun x => (reads x).trans (decision_true pairs x).symm) r ε gap L hard
  exact ⟨A,r*q,card.symm ▸ Nat.mul_le_mul_left r lower, card.symm ▸ Nat.mul_le_mul_left r upper,
    noShort_matchingCopies r long, degree_matchingCopies r B degree, copies_satisfiable r B sat,
    Nat.mul_pos rPos qPos, sides, conclusion⟩

end PEqualNP.SparsePartite
