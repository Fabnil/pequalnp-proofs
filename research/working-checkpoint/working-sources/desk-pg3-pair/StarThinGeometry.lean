import PG3MaximalTests

namespace PnpResearch.PG3Maximal

/-- The lines incident to one point. -/
def pencil (p : Label) : Finset Label :=
  Finset.univ.filter (incident p)

/-- The lines used by the point stars in `S`. -/
def starLines (S : Finset Label) : Finset Label :=
  S.biUnion pencil

theorem mem_pencil {p l : Label} : l ∈ pencil p ↔ incident p l := by
  simp [pencil]

theorem pencil_card (p : Label) : (pencil p).card = 4 := by
  have all : ∀ p : Label, (pencil p).card = 4 := by decide +kernel
  exact all p

theorem connecting_line (p q : Label) : ∃ l, incident p l ∧ incident q l := by
  have all : ∀ p q : Label, ∃ l, incident p l ∧ incident q l := by decide +kernel
  exact all p q

/-- A noncollinear point set blocks at least two lines in every pencil. -/
theorem thin_pencil_of_noncollinear (c : Label) (P L : Finset Label)
    (noncollinear : ¬ ∃ l, ∀ p ∈ P, incident p l)
    (lines : L ⊆ pencil c) (independent : L ⊆ avoidingLines P) : L.card ≤ 2 := by
  classical
  have nonempty : P.Nonempty := by
    by_contra none
    exact noncollinear ⟨0, fun p hp => (none ⟨p, hp⟩).elim⟩
  obtain ⟨p, hp⟩ := nonempty
  obtain ⟨a, ca, pa⟩ := connecting_line c p
  have other : ∃ q ∈ P, ¬ incident q a := by
    by_contra! every
    exact noncollinear ⟨a, every⟩
  obtain ⟨q, hq, qa⟩ := other
  obtain ⟨b, cb, qb⟩ := connecting_line c q
  have diff : a ≠ b := by
    intro eq
    subst b
    exact qa qb
  have sub : L ⊆ ((pencil c).erase a).erase b := by
    intro l hl
    have avoid := mem_avoidingLines.mp (independent hl)
    exact Finset.mem_erase.mpr ⟨fun eq => avoid q hq (eq.symm ▸ qb),
      Finset.mem_erase.mpr ⟨fun eq => avoid p hp (eq.symm ▸ pa), lines hl⟩⟩
  have aMem : a ∈ pencil c := mem_pencil.mpr ca
  have bMem : b ∈ (pencil c).erase a := Finset.mem_erase.mpr ⟨diff.symm, mem_pencil.mpr cb⟩
  have aCard := Finset.card_erase_of_mem aMem
  have bCard := Finset.card_erase_of_mem bMem
  have cCard := pencil_card c
  have le := Finset.card_le_card sub
  omega

theorem thin_in_four_stars (S P L : Finset Label) (bound : S.card ≤ 4)
    (points : P ⊆ S) (lines : L ⊆ starLines S) (independent : L ⊆ avoidingLines P) :
    P.card ≤ 2 ∨ (P.card = 3 ∧ ∃ l, ∀ p ∈ P, incident p l) ∨ L.card ≤ 2 := by
  classical
  by_cases fewPoints : P.card ≤ 2
  · exact Or.inl fewPoints
  by_cases collinearTriple : P.card = 3 ∧ ∃ l, ∀ p ∈ P, incident p l
  · exact Or.inr (Or.inl collinearTriple)
  refine Or.inr (Or.inr ?_)
  by_contra! manyLines
  have source {l : Label} (hl : l ∈ L) : ∃ c ∈ S \ P, l ∈ pencil c := by
    obtain ⟨c, hc, edge⟩ := Finset.mem_biUnion.mp (lines hl)
    have avoid := mem_avoidingLines.mp (independent hl)
    exact ⟨c, Finset.mem_sdiff.mpr ⟨hc, fun hit => avoid c hit (mem_pencil.mp edge)⟩, edge⟩
  obtain ⟨l, hl⟩ := Finset.card_pos.mp (show 0 < L.card by omega)
  obtain ⟨c, hc, _⟩ := source hl
  have remaining := Finset.card_sdiff_of_subset points
  have remainingPos : 0 < (S \ P).card := Finset.card_pos.mpr ⟨c, hc⟩
  have pCard : P.card = 3 := by omega
  have remainingOne : (S \ P).card ≤ 1 := by omega
  have noncollinear : ¬ ∃ l, ∀ p ∈ P, incident p l := fun h => collinearTriple ⟨pCard, h⟩
  have inPencil : L ⊆ pencil c := by
    intro l hl
    obtain ⟨d, hd, edge⟩ := source hl
    have same := (Finset.card_le_one.mp remainingOne) d hd c hc
    simpa only [same] using edge
  exact (not_le_of_gt manyLines) (thin_pencil_of_noncollinear c P L noncollinear inPencil independent)

def fiveStarCenters : Finset Label := {0, 1, 2, 3, 4}
def fiveStarPoints : Finset Label := {0, 1, 2}
def fiveStarLines : Finset Label := {3, 7, 8}

theorem fiveStar_exception :
    fiveStarCenters.card = 5 ∧ fiveStarPoints.card = 3 ∧ fiveStarLines.card = 3 ∧
      fiveStarPoints ⊆ fiveStarCenters ∧ fiveStarLines ⊆ starLines fiveStarCenters ∧
      fiveStarLines ⊆ avoidingLines fiveStarPoints ∧
      (¬ ∃ l, ∀ p ∈ fiveStarPoints, incident p l) ∧
      (¬ ∃ p, ∀ l ∈ fiveStarLines, incident p l) := by
  decide +kernel

theorem fiveStar_no_degenerate_dominates (T : Finset Label) (shape : degenerate T)
    (points : fiveStarPoints ⊆ T) (lines : fiveStarLines ⊆ avoidingLines T) : False := by
  obtain ⟨_, _, _, _, _, _, noncollinear, nonconcurrent⟩ := fiveStar_exception
  rcases shape with ⟨l, collinear⟩ | ⟨p, concurrent⟩
  · exact noncollinear ⟨l, fun p hp => collinear p (points hp)⟩
  · exact nonconcurrent ⟨p, fun l hl => concurrent l (lines hl)⟩

theorem fiveStar_no_desk_degenerate_dominates (T : Finset Label)
    (shape : T.card ≤ 2 ∨ (avoidingLines T).card ≤ 2 ∨
      (T.card = 3 ∧ ∃ l, ∀ p ∈ T, incident p l))
    (points : fiveStarPoints ⊆ T) (lines : fiveStarLines ⊆ avoidingLines T) : False := by
  obtain ⟨_, pCard, lCard, _, _, _, noncollinear, _⟩ := fiveStar_exception
  rcases shape with fewPoints | fewLines | ⟨_, l, collinear⟩
  · have le := Finset.card_le_card points
    omega
  · have le := Finset.card_le_card lines
    omega
  · exact noncollinear ⟨l, fun p hp => collinear p (points hp)⟩

end PnpResearch.PG3Maximal
