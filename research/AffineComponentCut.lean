import AffineCutSupport
import DegreeTwoAffineSupport

namespace PEqualNP.ResolutionCover.SliceComparator.AffineParityCut

open scoped BigOperators

variable {I : Type} [Fintype I] {m L : ℕ}

namespace Blocks

variable (A : Blocks I m L)

private theorem layerCoeff_as_sum (u : I → F₂) (i : Fin (L+1)) (j : Fin m) :
    A.layerCoeff u i j =
      ∑ r ∈ Finset.univ.filter (fun r => (A.event r).val ≤ i.val), u r * A.coeff r (i,j) := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro r _
  by_cases event : (A.event r).val ≤ i.val <;> simp [prefixWeight,event]

/-- At degree two, one row component suffices for any feasible support footprint. -/
theorem exists_supported_cut_iff_component (visible : Interfaces m L)
    (degree : ∀ v, (DegreeTwo.rowSupport A.coeff v).card ≤ 2) :
    (∃ c, LayeredGraphCut A.graph c ∧ CutInterfaceAbstraction.Supported visible c) ↔
      ∃ r : I, let u := DegreeTwo.componentMultiplier (DegreeTwo.rowSupport A.coeff) r
        A.Inconsistent u ∧ ∀ i j, j ∉ visible i → A.layerCoeff u i j = 0 := by
  rw [A.exists_supported_cut_iff_certificate]
  constructor
  · rintro ⟨u,cert,vanishes⟩
    obtain ⟨r,_,cancel,rhs,preserves⟩ :=
      DegreeTwo.matrix_single_component_certificate A.coeff A.rhs u degree cert.1 cert.2
    refine ⟨r, ⟨cancel,rhs⟩, ?_⟩
    intro i j outside
    rw [A.layerCoeff_as_sum]
    exact preserves _ (i,j) ((A.layerCoeff_as_sum u i j).symm.trans (vanishes i j outside))
  · rintro ⟨r,cert,vanishes⟩
    exact ⟨_, cert, vanishes⟩

end Blocks
end PEqualNP.ResolutionCover.SliceComparator.AffineParityCut
