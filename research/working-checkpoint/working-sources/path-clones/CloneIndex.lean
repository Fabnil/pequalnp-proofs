import PathProductAssignment
import Mathlib.Data.Fintype.Sort
import Mathlib.Order.Sigma

namespace PEqualNP.ResolutionCover.PathScale

open scoped BigOperators

variable {s : ℕ} {gates : Finset (Fin s)}

abbrev ProductCloneLabels (P : ↥gates → Finset ℝ) := Σ g : ↥gates, ↥(P g)

def cloneCount (P : ↥gates → Finset ℝ) : ℕ := ∑ g : ↥gates, (P g).card

def cloneGates (P : ↥gates → Finset ℝ) : Finset (Fin (cloneCount P)) := Finset.univ

theorem cloneGates_card (P : ↥gates → Finset ℝ) :
    (cloneGates P).card = ∑ g : ↥gates, (P g).card := by
  rw [cloneGates, Finset.card_univ, Fintype.card_fin, cloneCount]

private noncomputable def cloneRank (P : ↥gates → Finset ℝ) :
    Lex (ProductCloneLabels P) ≃o Fin (cloneCount P) :=
  (monoEquivOfFin (Lex (ProductCloneLabels P)) (by
    rw [← Fintype.card_congr (toLex : ProductCloneLabels P ≃ Lex (ProductCloneLabels P))]
    simp only [ProductCloneLabels, Fintype.card_sigma, Fintype.card_coe, cloneCount])).symm

/-- Number clone labels by original gate, then by path product within that gate. -/
noncomputable def cloneEquiv (P : ↥gates → Finset ℝ) :
    ProductCloneLabels P ≃ ↥(cloneGates P) where
  toFun a := ⟨cloneRank P (toLex a), Finset.mem_univ _⟩
  invFun i := ofLex ((cloneRank P).symm i.val)
  left_inv a := by simp only [OrderIso.symm_apply_apply, ofLex_toLex]
  right_inv i := Subtype.ext (by simp only [toLex_ofLex, OrderIso.apply_symm_apply])

theorem cloneEquiv_earlier (P : ↥gates → Finset ℝ) {a b : ProductCloneLabels P}
    (earlier : a.1.val.val < b.1.val.val) :
    (cloneEquiv P a).val.val < (cloneEquiv P b).val.val := by
  have ordered : toLex a < toLex b := Sigma.Lex.lt_def.mpr (Or.inl earlier)
  exact (cloneRank P).lt_iff_lt.mpr ordered

theorem cloneEquiv_earlier_iff (P : ↥gates → Finset ℝ) (a b : ProductCloneLabels P)
    (different : a.1 ≠ b.1) :
    (cloneEquiv P a).val.val < (cloneEquiv P b).val.val ↔ a.1.val.val < b.1.val.val := by
  refine ⟨?_, cloneEquiv_earlier P⟩
  intro earlier
  have ordered : toLex a < toLex b := (cloneRank P).lt_iff_lt.mp earlier
  rcases Sigma.Lex.lt_def.mp ordered with original | ⟨same, _⟩
  · exact original
  · exact (different same).elim

end PEqualNP.ResolutionCover.PathScale
