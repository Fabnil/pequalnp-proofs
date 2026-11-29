import BinaryScoreGap
import CliqueBoardGap
import MonotoneRealProjection

namespace PEqualNP.ResolutionCover.BinaryWeights

open PEqualNP.ProofComplexity (Satisfiable)
open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.MonotoneMatching (Edge IsClique clique_weight_board)
open PerfectCover (Triple perfectCNF matchingCopies card_matchingCopies noShort_matchingCopies
  degree_matchingCopies card_matchingCopies_shore)
open Polytope (point)

noncomputable def cliqueDecision {n : ℕ} (k : Fin (n+1)) (x : Edge n → Bool) : Bool := by
  classical
  exact decide (∃ S, IsClique k x S)

theorem cliqueDecision_true {n : ℕ} (k : Fin (n+1)) (x : Edge n → Bool) :
    cliqueDecision k x = true ↔ ∃ S, IsClique k x S := by
  classical
  simp [cliqueDecision]

private theorem wired_input_point {U V : Type} (wires : V → Bool ⊕ U) (x : U → Bool) :
    MonotoneReal.inputWeights wires x = point (enabled wires x) := by
  funext t
  cases eq : wires t <;> simp [MonotoneReal.inputWeights, MonotoneReal.projectInput,
    MonotoneReal.binary, MonotoneReal.bitValue, point, enabled, eq]

/-- An external lower bound for real monotone CLIQUE circuits transfers to
binary additive approximation on disjoint copies of a fixed, balanced 3DM board.
The circuit budget counts all vertices, and one threshold is added by the reduction. -/
theorem monotone_real_binary_matching_lower_bound {n : ℕ} (k : Fin (n+1))
    (h r : ℕ) (hTwo : 2 ≤ h) (rPos : 0 < r) (ε : ℝ) (gap : 2*ε < (r : ℝ)) (L : ℕ)
    (hard : ∀ g, MonotoneRealDecides (Edge n) g (cliqueDecision k) → L ≤ g) :
    ∃ (B : Finset Triple) (q : ℕ),
      r*Fintype.card (Edge n) ≤ B.card ∧ B.card ≤ r*(5880*2^h*(n+1)^2) ∧
      NoShort h B ∧ (∀ i j, (degreeFiber B i j).card ≤ 3) ∧
      Satisfiable (perfectCNF B) ∧ 0 < q ∧
      (∀ i : Fin 3, (B.image (fun t => t i)).card = q) ∧
      (∀ s (C : MonotoneReal.Circuit ↥B s), Approximates B (fun w => C.eval w C.output) ε → L ≤ s+1) ∧
      (∀ s (C : ScaledMaxPlus.Circuit ↥B s), ScaledMaxPlus.ApproximatesBinaryOptimization B C ε →
        L ≤ s+1) := by
  obtain ⟨P, wires, q, edgeCard, size, long, degree, sat, qPos, balanced, reads⟩ :=
    clique_weight_board k h hTwo
  let B := matchingCopies r P
  have card : B.card = r*P.card := card_matchingCopies r P
  have sides (i : Fin 3) : (B.image (fun t => t i)).card = r*q := by
    change ((matchingCopies r P).image (fun t => t i)).card = r*q
    rw [card_matchingCopies_shore r P i, balanced i]
  have realBound (s : ℕ) (C : MonotoneReal.Circuit ↥B s)
      (approx : Approximates B (fun w => C.eval w C.output) ε) : L ≤ s+1 := by
    apply hard (s+1)
    apply MonotoneReal.project_threshold_decides C (copyWires r P wires)
      ((r : ℝ)*(q : ℝ)-(r : ℝ)/2) (cliqueDecision k)
    intro x
    rw [wired_input_point, cliqueDecision_true]
    exact (copied_score_threshold r P q (balanced 0) wires _ ε gap approx x).trans (reads x)
  refine ⟨B, r*q, card.symm ▸ Nat.mul_le_mul_left r edgeCard, card.symm ▸ Nat.mul_le_mul_left r size,
    noShort_matchingCopies r long, degree_matchingCopies r P degree,
    copies_satisfiable r P sat, Nat.mul_pos rPos qPos, sides, realBound, ?_⟩
  intro s C approx
  let D : MonotoneReal.Circuit ↥B s := MonotoneReal.Circuit.ofScaledMaxPlus C
  have same : (fun w => D.eval w D.output) = (fun w => ScaledMaxPlus.eval C w C.output) := by
    funext w
    exact MonotoneReal.eval_ofScaledMaxPlus C w C.output
  apply realBound s D
  rw [same]
  exact approx

end PEqualNP.ResolutionCover.BinaryWeights
