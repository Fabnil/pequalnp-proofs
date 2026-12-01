import AffineCutSupport
import AffineParityCompiler
import CbEssentialSupport

namespace PEqualNP.ResolutionCover.SliceComparator.AffineParityCut.Blocks

open PEqualNP.Outside.L_lib_823 (Cb)

variable {I : Type} [Fintype I] {m L s : ℕ} (A : Blocks I m L)

private theorem cb_cut_layer_of_support (u : I → F₂) (i : Fin (L+1)) (S : Finset (Fin m))
    (outside : ∀ j, j ∉ S → A.layerCoeff u i j = 0) :
    Cb (Fin m) (max 1 (4*(S.card-1))) (A.cut u i) := by
  apply Cb.congr (cb_affine_of_support S (A.layerCoeff u i) (A.layerRhs u i) outside)
  intro x
  apply Bool.eq_iff_iff.mpr
  exact ⟨fun yes => (A.cut_true u i x).mpr (of_decide_eq_true yes),
    fun yes => decide_eq_true ((A.cut_true u i x).mp yes)⟩

/-- Safety of linear transitions gives one linear-size parity test per state. -/
theorem safe_compiled_cut (safe : ¬ A.graph.HasFullPath) :
    ∃ u, A.Inconsistent u ∧ LayeredGraphCut A.graph (A.cut u) ∧
      ∀ i, Cb (Fin m) (max 1 (4*(m-1))) (A.cut u i) := by
  obtain ⟨u, cert⟩ := A.inconsistent_iff_safe.mpr safe
  refine ⟨u, cert, A.cut_valid cert, fun i => ?_⟩
  simpa only [Finset.card_univ, Fintype.card_fin] using
    A.cb_cut_layer_of_support u i Finset.univ (by simp)

theorem compiled_cut_replacement {c : Fin (L+1) → LayeredWord m → Bool}
    (positive : 1 ≤ s) (valid : LayeredGraphCut A.graph c)
    (compiled : ∀ i, Cb (Fin m) s (c i)) :
    ∃ u, A.Inconsistent u ∧ LayeredGraphCut A.graph (A.cut u) ∧
      ∀ i, Cb (Fin m) (4*s) (A.cut u i) := by
  classical
  have support (i : Fin (L+1)) : ∃ S : Finset (Fin m), S.card ≤ s+1 ∧
      ∀ x y, CutInterfaceAbstraction.Agree S x y → c i x = c i y :=
    cb_essential_support (compiled i)
  choose visible count depends using support
  obtain ⟨u, cert, outside⟩ :=
    A.exists_inconsistent_with_support valid (visible := visible) depends
  refine ⟨u, cert, A.cut_valid cert, fun i => ?_⟩
  have size := count i
  have parity := A.cb_cut_layer_of_support u i (visible i) (outside i)
  exact parity.mono (by omega)

end PEqualNP.ResolutionCover.SliceComparator.AffineParityCut.Blocks
