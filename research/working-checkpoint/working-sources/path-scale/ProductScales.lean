import CutDiagrams

namespace PEqualNP.ResolutionCover.PathScale

variable {V : Type} {s : ℕ} {gates : Finset (Fin s)}

/-- Product sets for the positive dependency paths from each minimum to the output. -/
structure ProductCover (D : Diagram V gates) where
  products : ↥gates → Finset ℝ
  nonempty : ∀ h, (products h).Nonempty
  positive : ∀ h p, p ∈ products h → 0 < p
  output_mem : ∀ h, 0 < D.output.prior h → D.output.prior h ∈ products h
  left_mem : ∀ g h, 0 < (D.left g).prior h →
    ∀ p ∈ products g, (D.left g).prior h * p ∈ products h
  right_mem : ∀ g h, 0 < (D.right g).prior h →
    ∀ p ∈ products g, (D.right g).prior h * p ∈ products h

variable {D : Diagram V gates}

noncomputable def ProductCover.minimumScale (P : ProductCover D) (h : ↥gates) : ℝ :=
  (P.products h).min' (P.nonempty h)

theorem ProductCover.minimumScale_mem (P : ProductCover D) (h : ↥gates) :
    P.minimumScale h ∈ P.products h :=
  Finset.min'_mem _ _

theorem ProductCover.minimumScale_pos (P : ProductCover D) (h : ↥gates) :
    0 < P.minimumScale h :=
  P.positive h _ (P.minimumScale_mem h)

theorem ProductCover.minimumScale_le (P : ProductCover D) (h : ↥gates) {p : ℝ}
    (member : p ∈ P.products h) : P.minimumScale h ≤ p :=
  Finset.min'_le _ _ member

private theorem ProductCover.ratio_bounds (P : ProductCover D) {ρ : ℝ}
    (spread : ∀ h p, p ∈ P.products h → p ≤ ρ * P.minimumScale h)
    (h : ↥gates) {p : ℝ} (member : p ∈ P.products h) :
    1 ≤ p / P.minimumScale h ∧ p / P.minimumScale h ≤ ρ := by
  have positive := P.minimumScale_pos h
  exact ⟨(le_div_iff₀ positive).mpr (by simpa only [one_mul] using P.minimumScale_le h member),
    (div_le_iff₀ positive).mpr (spread h p member)⟩

/-- Scaling each gate by its minimum path product normalizes each positive edge
into the interval from one to the maximum allowed path-product ratio. -/
theorem ProductCover.compatible (P : ProductCover D) (ρ : ℝ)
    (spread : ∀ h p, p ∈ P.products h → p ≤ ρ * P.minimumScale h) :
    D.Compatible P.minimumScale ρ := by
  refine ⟨P.minimumScale_pos, ?_, ?_, ?_⟩
  · intro g h
    rcases eq_or_lt_of_le ((D.left g).prior_nonneg h) with zero | positive
    · exact Or.inl zero.symm
    · refine Or.inr (P.ratio_bounds spread h ?_)
      simpa only [mul_comm] using P.left_mem g h positive _ (P.minimumScale_mem g)
  · intro g h
    rcases eq_or_lt_of_le ((D.right g).prior_nonneg h) with zero | positive
    · exact Or.inl zero.symm
    · refine Or.inr (P.ratio_bounds spread h ?_)
      simpa only [mul_comm] using P.right_mem g h positive _ (P.minimumScale_mem g)
  · intro h
    rcases eq_or_lt_of_le (D.output.prior_nonneg h) with zero | positive
    · exact Or.inl zero.symm
    · exact Or.inr (by
        simpa only [one_mul] using P.ratio_bounds spread h (P.output_mem h positive))

end PEqualNP.ResolutionCover.PathScale
