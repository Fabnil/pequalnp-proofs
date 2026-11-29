import SignedBinaryMaxGates

namespace PEqualNP.ResolutionCover.BinaryWeights

open PerfectCover (Triple matchingCopies)
open Polytope (point)

private theorem marked_input_point {U V : Type} (wires : V → Bool ⊕ U) (x : U → Bool) :
    MonotoneReal.inputWeights wires x = point (enabled wires x) := by
  funext t
  cases image : wires t <;> simp [MonotoneReal.inputWeights, MonotoneReal.projectInput,
    MonotoneReal.binary, MonotoneReal.bitValue, point, enabled, image]

/-- A monotone real lower bound transfers along a fixed marking of a perfect
matching board. Taking copies increases the admissible binary approximation error. -/
theorem marked_board_hardness {U : Type} (B : Finset Triple) (q : ℕ)
    (bank : (B.image (fun t => t 0)).card = q) (wires : ↥B → Bool ⊕ U)
    (f : (U → Bool) → Bool) (reads : ∀ x, FullyEnabled B (enabled wires x) ↔ f x = true)
    (r : ℕ) (ε : ℝ) (gap : 2 * ε < (r : ℝ)) (L : ℕ)
    (hard : ∀ s, MonotoneRealDecides U s f → L ≤ s) :
    (∀ s (C : MonotoneReal.Circuit ↥(matchingCopies r B) s),
      Approximates (matchingCopies r B) (fun w => C.eval w C.output) ε → L ≤ s + 1) ∧
    (∀ s (C : ScaledMaxPlus.Circuit ↥(matchingCopies r B) s),
      ScaledMaxPlus.ApproximatesBinaryOptimization (matchingCopies r B) C ε →
        L ≤ 2 * (C.maximumGates.card + 1) *
          ((matchingCopies r B).card + C.maximumGates.card + 1) + 1) := by
  let B' := matchingCopies r B
  have realBound (s : ℕ) (C : MonotoneReal.Circuit ↥B' s)
      (approx : Approximates B' (fun w => C.eval w C.output) ε) : L ≤ s + 1 := by
    apply hard (s + 1)
    apply MonotoneReal.project_threshold_decides C (copyWires r B wires)
      ((r : ℝ) * (q : ℝ) - (r : ℝ) / 2) f
    intro x
    rw [marked_input_point]
    exact (copied_score_threshold r B q bank wires _ ε gap approx x).trans (reads x)
  refine ⟨realBound, ?_⟩
  intro s C approx
  obtain ⟨t, D, cost, same⟩ := ScaledMaxPlus.compress_to_monotone_real C
  have values : (fun w => D.eval w D.output) = (fun w => ScaledMaxPlus.eval C w C.output) :=
    funext same
  have approxD : Approximates B' (fun w => D.eval w D.output) ε := by
    rw [values]
    exact approx
  have budget : t ≤ 2 * (C.maximumGates.card + 1) *
      (B'.card + C.maximumGates.card + 1) := by
    simpa only [ScaledMaxPlus.compressionBudget, Fintype.card_coe] using cost
  exact (realBound t D approxD).trans (Nat.add_le_add_right budget 1)

end PEqualNP.ResolutionCover.BinaryWeights
