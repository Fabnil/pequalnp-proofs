import AffineMonotoneCompression

namespace PEqualNP.SparsePartite

open PEqualNP.ProofComplexity (Satisfiable)
open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ResolutionCover
open PEqualNP.ResolutionCover.PerfectCover (Triple perfectCNF)

variable {k m : ℕ} {U : Type} [Fintype U]

/-- The binary matching lower bound applies when affine gates are free and only the
other monotone gates are charged. -/
theorem sparse_partite_affine_monotone_lower_bound
    (pairs : TestPairs k m U) (kPos : 0 < k) (mPos : 0 < m)
    (h r : ℕ) (hTwo : 2 ≤ h) (rPos : 0 < r) (ε : ℝ) (gap : 2*ε < (r : ℝ)) (L : ℕ)
    (hard : ∀ s, MonotoneRealDecides U s (decision pairs) → L ≤ s) :
    ∃ (B : Finset Triple) (q : ℕ),
      r*(2*k*m+k+Fintype.card U) ≤ B.card ∧
      B.card ≤ r*(294*2^h*(11*k*m+3*k+8*Fintype.card U)) ∧ NoShort h B ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧ 0 < q ∧
      (∀ i : Fin 3, (B.image (fun t => t i)).card = q) ∧
      ∀ s (C : AffineMonotone.Circuit ↥B s),
        BinaryWeights.Approximates B (fun w => AffineMonotone.eval C w C.output) ε →
        L ≤ 2*(C.nonlinearGates.card+1)*(B.card+C.nonlinearGates.card+1)+1 := by
  obtain ⟨B, q, lower, upper, long, degree, sat, qPos, balanced, realBound, _⟩ :=
    sparse_partite_binary_lower_bound pairs kPos mPos h r hTwo rPos ε gap L hard
  refine ⟨B, q, lower, upper, long, degree, sat, qPos, balanced, ?_⟩
  intro s C approximation
  obtain ⟨t, D, tBound, evalEq⟩ := AffineMonotone.compress_to_monotone_real C
  have same : (fun w => D.eval w D.output) = (fun w => AffineMonotone.eval C w C.output) :=
    funext evalEq
  have approxD : BinaryWeights.Approximates B (fun w => D.eval w D.output) ε := by
    rw [same]
    exact approximation
  have size : t ≤ 2*(C.nonlinearGates.card+1)*(B.card+C.nonlinearGates.card+1) := by
    change t ≤ 2*(C.nonlinearGates.card+1)*(Fintype.card ↥B+C.nonlinearGates.card+1) at tBound
    simpa only [Fintype.card_coe] using tBound
  exact (realBound t D approxD).trans (Nat.add_le_add_right size 1)

end PEqualNP.SparsePartite
