import MaxGateCompression

namespace PEqualNP.ResolutionCover.ScaledMaxPlus

open PEqualNP.ProofComplexity (Satisfiable)
open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.MonotoneMatching (Edge)
open PerfectCover (Triple perfectCNF)
open BinaryWeights (Approximates cliqueDecision monotone_real_binary_matching_lower_bound)

/-- On the same fixed 3DM family, an external real monotone CLIQUE lower bound
constrains the number of maxima of a scaled max-plus circuit. Constants may be
arbitrary reals, and the additive error is measured only on binary objectives. -/
theorem binary_signed_maximum_gate_lower_bound {n : ℕ} (k : Fin (n+1))
    (h r : ℕ) (hTwo : 2 ≤ h) (rPos : 0 < r) (ε : ℝ) (gap : 2*ε < (r : ℝ)) (L : ℕ)
    (hard : ∀ g, MonotoneRealDecides (Edge n) g (cliqueDecision k) → L ≤ g) :
    ∃ (B : Finset Triple) (q : ℕ),
      r*Fintype.card (Edge n) ≤ B.card ∧ B.card ≤ r*(5880*2^h*(n+1)^2) ∧
      NoShort h B ∧ (∀ i j, (degreeFiber B i j).card ≤ 3) ∧
      Satisfiable (perfectCNF B) ∧ 0 < q ∧
      (∀ i : Fin 3, (B.image (fun t => t i)).card = q) ∧
      ∀ s (C : Circuit ↥B s), ApproximatesBinaryOptimization B C ε →
        L ≤ 2*(C.maximumGates.card+1)*(B.card+C.maximumGates.card+1)+1 := by
  obtain ⟨B, q, lower, upper, long, degree, sat, qPos, balanced, realBound, _⟩ :=
    monotone_real_binary_matching_lower_bound k h r hTwo rPos ε gap L hard
  refine ⟨B, q, lower, upper, long, degree, sat, qPos, balanced, ?_⟩
  intro s C approx
  obtain ⟨t, D, cost, exactEval⟩ := compress_to_monotone_real C
  have same : (fun w => D.eval w D.output) = (fun w => eval C w C.output) := funext exactEval
  have approxD : Approximates B (fun w => D.eval w D.output) ε := by
    rw [same]
    exact approx
  have budget : t ≤ 2*(C.maximumGates.card+1)*(B.card+C.maximumGates.card+1) := by
    simpa only [compressionBudget, Fintype.card_coe] using cost
  exact (realBound t D approxD).trans (Nat.add_le_add_right budget 1)

end PEqualNP.ResolutionCover.ScaledMaxPlus
