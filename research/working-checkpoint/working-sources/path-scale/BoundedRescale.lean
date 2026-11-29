import CutDiagrams

namespace PEqualNP.ResolutionCover.PathScale

variable {V G : Type} {s : ℕ} {gates : Finset (Fin s)}

def CutForm.WeightsBounded (F : CutForm V G) (U : ℝ) : Prop :=
  F.offset ≤ U ∧ (∀ v, F.raw v ≤ U) ∧ (∀ h, F.prior h ≤ U)

theorem CutForm.rescaleCap_bounded (F : CutForm V G) (T factor ρ : ℝ)
    (cutoff : 0 ≤ T) (unit : 0 ≤ factor) (scale : G → ℝ) (positive : ∀ h, 0 < scale h)
    (weights : F.rescalesBetween factor scale ρ) :
    (F.rescaleCap T factor cutoff unit scale positive).WeightsBounded (max T ρ) := by
  refine ⟨(cap_le _ _).trans (le_max_left _ _),
    fun _ => (cap_le _ _).trans (le_max_left _ _), ?_⟩
  intro h
  change factor*F.prior h/scale h ≤ max T ρ
  rcases weights h with zero | ⟨_, capped⟩
  · simpa only [zero, mul_zero, zero_div] using cutoff.trans (le_max_left T ρ)
  · exact capped.trans (le_max_right _ _)

def Diagram.WeightsBounded (D : Diagram V gates) (U : ℝ) : Prop :=
  (∀ g, (D.left g).WeightsBounded U ∧ (D.right g).WeightsBounded U) ∧
    D.output.WeightsBounded U

theorem Diagram.rescaleCap_bounded (D : Diagram V gates) (T ρ : ℝ) (cutoff : 0 ≤ T)
    (scale : ↥gates → ℝ) (compat : D.Compatible scale ρ) :
    (D.rescaleCap T cutoff scale compat.positive).WeightsBounded (max T ρ) :=
  ⟨fun g => ⟨(D.left g).rescaleCap_bounded T (scale g) ρ cutoff (compat.positive g).le
      scale compat.positive (compat.left g),
    (D.right g).rescaleCap_bounded T (scale g) ρ cutoff (compat.positive g).le
      scale compat.positive (compat.right g)⟩,
    D.output.rescaleCap_bounded T 1 ρ cutoff zero_le_one scale compat.positive compat.output⟩

end PEqualNP.ResolutionCover.PathScale
