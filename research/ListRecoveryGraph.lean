import ListRecoveryCutGap
import ZeroSinkCut

namespace PEqualNP.ResolutionCover.SliceComparator.ListRecoveryCutGap

open PairMaskGap
open PEqualNP.Outside.L_lib_823 (Cb Cmp)

variable {m q n w k ell s : ℕ}

def unpackGroups (Y : LayeredWord (m*q)) : Mask m q :=
  Y ∘ finProdFinEquiv

def packGroups (X : Mask m q) : LayeredWord (m*q) :=
  X ∘ finProdFinEquiv.symm

@[simp] theorem unpack_pack_groups (X : Mask m q) :
    unpackGroups (packGroups X) = X := by
  funext p
  simp [unpackGroups,packGroups,Function.comp_apply]

@[simp] theorem pack_unpack_groups (Y : LayeredWord (m*q)) :
    packGroups (unpackGroups Y) = Y := by
  funext i
  exact congrArg Y (finProdFinEquiv.apply_symm_apply i)

variable {encode : Encoding n m q} {test : Test n w}
variable {V : FiniteVerifier (m*q) (m*q)}

/-- Compiling the challenge predicate as an edge adds no readout gates. -/
theorem graph_cut_budget_exact
    (represents : ∀ Y, (∃ X, V Y X = true) ↔ Positive encode test k ell (unpackGroups Y))
    (kPos : 0 < k) (range : k ≤ m) (alphabet : ell+1 ≤ q) (budget : 1 ≤ s) :
    (∃ c, LayeredGraphCut (ZeroSinkCut.graph V) c ∧
      ∀ i, Cb (Fin (m*q)) s (c i)) ↔
      (m-1 ≤ s ∧ ∃ z, GoodCandidate test z) ∨ m+ell*(m-k+1)-1 ≤ s := by
  rw [ZeroSinkCut.compiledCut_iff V budget,
    ← compiled_separator_exact encode test kPos range alphabet]
  constructor
  · rintro ⟨d,compiled,zero,accepts⟩
    refine ⟨d ∘ packGroups, Cmp.sel finProdFinEquiv.symm compiled, zero, ?_⟩
    intro X positive
    have correct : Positive encode test k ell (unpackGroups (packGroups X)) := by simpa
    obtain ⟨Y,check⟩ := (represents (packGroups X)).mpr correct
    exact accepts _ _ check
  · rintro ⟨d,compiled,zero,accepts⟩
    refine ⟨d ∘ unpackGroups, Cmp.sel finProdFinEquiv compiled, zero, ?_⟩
    intro Y X checked
    exact accepts _ ((represents Y).mp ⟨X,checked⟩)

theorem listRecovery_graph_safe
    (represents : ∀ Y, (∃ X, V Y X = true) ↔ Positive encode test k ell (unpackGroups Y))
    (kPos : 0 < k) (alphabet : ell+1 ≤ q) : ¬ (ZeroSinkCut.graph V).HasFullPath := by
  apply (ZeroSinkCut.safe_iff V).mpr
  intro X
  apply Bool.eq_false_of_not_eq_true
  intro accepted
  exact not_positive_zero encode test kPos (by omega) ((represents _).mp ⟨X,accepted⟩)

end PEqualNP.ResolutionCover.SliceComparator.ListRecoveryCutGap
