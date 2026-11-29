import ThinExtensions
import StarThinGeometry

namespace PnpResearch.PG3Maximal

theorem covered_by_cardThin_iff (P L : Finset Label) (independent : L ⊆ avoidingLines P) :
    (∃ Q, closed Q ∧ CardThin Q ∧ P ⊆ Q ∧ L ⊆ avoidingLines Q) ↔
      P.card ≤ 2 ∨ (P.card = 3 ∧ ∃ l : Label, ∀ p ∈ P, incident p l) ∨ L.card ≤ 2 := by
  constructor
  · rintro ⟨Q, _, thin, points, lines⟩
    rcases thin with small | small | ⟨three, l, collinear⟩
    · exact Or.inl ((Finset.card_le_card points).trans small)
    · exact Or.inr (Or.inr ((Finset.card_le_card lines).trans small))
    · by_cases small : P.card ≤ 2
      · exact Or.inl small
      · have card := Finset.card_le_card points
        exact Or.inr (Or.inl ⟨by omega, l, fun p hp => collinear p (points hp)⟩)
  · exact thin_negative_extension P L independent

/-- Independent supports of the chosen five-star restriction that have no
degenerate maximal negative extension. -/
def uncoveredFiveStarCases : Finset (Finset Label × Finset Label) :=
  (fiveStarCenters.powerset.filter (fun P =>
    3 ≤ P.card ∧ ¬ (P.card = 3 ∧ ∃ l : Label, ∀ p ∈ P, incident p l))).biUnion fun P =>
    ((starLines fiveStarCenters ∩ avoidingLines P).powerset.filter (fun L => 3 ≤ L.card)).image
      (fun L => (P, L))

private theorem mem_uncoveredFiveStarCases_raw (P L : Finset Label) :
    (P, L) ∈ uncoveredFiveStarCases ↔
      P ⊆ fiveStarCenters ∧ L ⊆ starLines fiveStarCenters ∧ L ⊆ avoidingLines P ∧
      3 ≤ P.card ∧ ¬ (P.card = 3 ∧ ∃ l : Label, ∀ p ∈ P, incident p l) ∧ 3 ≤ L.card := by
  simp only [uncoveredFiveStarCases, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset,
    Finset.mem_image]
  constructor
  · rintro ⟨P', ⟨points, cp, ncol⟩, L', ⟨lines, cl⟩, same⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact ⟨points, fun l hl => (Finset.mem_inter.mp (lines hl)).1,
      fun l hl => (Finset.mem_inter.mp (lines hl)).2, cp, ncol, cl⟩
  · rintro ⟨points, lines, independent, cp, ncol, cl⟩
    exact ⟨P, ⟨points, cp, ncol⟩, L, ⟨fun l hl => Finset.mem_inter.mpr
      ⟨lines hl, independent hl⟩, cl⟩, rfl⟩

theorem mem_uncoveredFiveStarCases_iff (P L : Finset Label) :
    (P, L) ∈ uncoveredFiveStarCases ↔
      P ⊆ fiveStarCenters ∧ L ⊆ starLines fiveStarCenters ∧ L ⊆ avoidingLines P ∧
        ¬ ∃ Q, closed Q ∧ CardThin Q ∧ P ⊆ Q ∧ L ⊆ avoidingLines Q := by
  rw [mem_uncoveredFiveStarCases_raw]
  constructor
  · rintro ⟨points, lines, independent, cp, ncol, cl⟩
    refine ⟨points, lines, independent, fun extension => ?_⟩
    rcases (covered_by_cardThin_iff P L independent).mp extension with small | collinear | small
    · omega
    · exact ncol collinear
    · omega
  · rintro ⟨points, lines, independent, noExtension⟩
    have notThin := fun thin => noExtension ((covered_by_cardThin_iff P L independent).mpr thin)
    have manyPoints : ¬ P.card ≤ 2 := fun small => notThin (Or.inl small)
    have manyLines : ¬ L.card ≤ 2 := fun small => notThin (Or.inr (Or.inr small))
    exact ⟨points, lines, independent, by omega, fun col => notThin (Or.inr (Or.inl col)), by omega⟩

theorem uncoveredFiveStarCases_card : uncoveredFiveStarCases.card = 8 := by
  decide +kernel

theorem uncoveredFiveStarCases_sizes (t : Finset Label × Finset Label)
    (ht : t ∈ uncoveredFiveStarCases) : t.1.card = 3 ∧ t.2.card = 3 := by
  have all : uncoveredFiveStarCases.filter (fun t => t.1.card = 3 ∧ t.2.card = 3) =
      uncoveredFiveStarCases := by
    decide +kernel
  have member : t ∈ uncoveredFiveStarCases.filter (fun t => t.1.card = 3 ∧ t.2.card = 3) :=
    all.symm ▸ ht
  exact (Finset.mem_filter.mp member).2

end PnpResearch.PG3Maximal
