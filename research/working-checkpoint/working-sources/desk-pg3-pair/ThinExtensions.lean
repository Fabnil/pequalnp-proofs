import PG3MaximalTests

namespace PnpResearch.PG3Maximal

/-- The three degenerate cases in the order-three plane card. -/
def CardThin (S : Finset Label) : Prop :=
  S.card ≤ 2 ∨ (avoidingLines S).card ≤ 2 ∨
    (S.card = 3 ∧ ∃ l : Label, ∀ p ∈ S, incident p l)

private theorem of_card_le_two {F : Finset Label → Prop} (empty : F ∅)
    (pair : ∀ a b : Label, F {a, b}) {S : Finset Label} (small : S.card ≤ 2) : F S := by
  have casesCard : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
  rcases casesCard with zero | one | two
  · have same := Finset.card_eq_zero.mp zero
    rwa [same]
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp one
    simpa using pair a a
  · obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp two
    exact pair a b

private theorem point_pair_closed : ∀ a b : Label, closed {a, b} := by
  unfold closed
  decide +kernel

private theorem line_pair_closed : ∀ a b : Label,
    avoidingLines (avoidingPoints {a, b}) = {a, b} := by
  decide +kernel

theorem closed_card_le_two {P : Finset Label} (small : P.card ≤ 2) : closed P :=
  of_card_le_two (show closed ∅ by unfold closed; decide +kernel) point_pair_closed small

theorem avoidingLines_avoidingPoints_card_le_two {L : Finset Label} (small : L.card ≤ 2) :
    avoidingLines (avoidingPoints L) = L :=
  of_card_le_two (F := fun L => avoidingLines (avoidingPoints L) = L)
    (by decide +kernel) line_pair_closed small

private def incidentPoints (l : Label) : Finset Label :=
  Finset.univ.filter (fun p => incident p l)

private theorem incidentPoints_card : ∀ l : Label, (incidentPoints l).card = 4 := by
  decide +kernel

private theorem erase_line_closed : ∀ l p : Label, p ∈ incidentPoints l →
    closed ((incidentPoints l).erase p) := by
  unfold closed
  decide +kernel

theorem closed_collinear_three {P : Finset Label} (card : P.card = 3)
    (collinear : ∃ l : Label, ∀ p ∈ P, incident p l) : closed P := by
  obtain ⟨l, onLine⟩ := collinear
  have contained : P ⊆ incidentPoints l := by
    intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, onLine p hp⟩
  have fewer : P.card < (incidentPoints l).card := by
    norm_num [card, incidentPoints_card]
  obtain ⟨p, hp, omitted⟩ := Finset.exists_mem_notMem_of_card_lt_card fewer
  have same : P = (incidentPoints l).erase p := by
    apply Finset.eq_of_subset_of_card_le
    · intro q hq
      exact Finset.mem_erase.mpr ⟨fun eq => omitted (eq ▸ hq), contained hq⟩
    · norm_num [Finset.card_erase_of_mem hp, incidentPoints_card, card]
  rw [same]
  exact erase_line_closed l p hp

theorem avoidingLines_card_eq_natCard (P : Finset Label) :
    (avoidingLines P).card = Nat.card {l : Label // ∀ p ∈ P, ¬incident p l} := by
  let e : ↥(avoidingLines P) ≃ {l : Label // ∀ p ∈ P, ¬incident p l} :=
    Equiv.subtypeEquivRight (fun _ => mem_avoidingLines)
  rw [← Nat.card_congr e]
  simp [Nat.card_eq_fintype_card]

/-- A thin independent point-line rectangle extends to one of the card's
degenerate maximal negatives. -/
theorem thin_negative_extension (P L : Finset Label) (independent : L ⊆ avoidingLines P)
    (thin : P.card ≤ 2 ∨ (P.card = 3 ∧ ∃ l : Label, ∀ p ∈ P, incident p l) ∨ L.card ≤ 2) :
    ∃ Q : Finset Label, closed Q ∧ CardThin Q ∧ P ⊆ Q ∧ L ⊆ avoidingLines Q := by
  rcases thin with small | ⟨three, collinear⟩ | small
  · exact ⟨P, closed_card_le_two small, Or.inl small, Finset.Subset.rfl, independent⟩
  · exact ⟨P, closed_collinear_three three collinear, Or.inr (Or.inr ⟨three, collinear⟩),
      Finset.Subset.rfl, independent⟩
  · let Q := avoidingPoints L
    have lines : avoidingLines Q = L := avoidingLines_avoidingPoints_card_le_two small
    have maximal : closed Q := by
      unfold closed
      rw [lines]
    have lineSize : (avoidingLines Q).card ≤ 2 := lines.symm ▸ small
    have points : P ⊆ Q := by
      intro p hp
      exact mem_avoidingPoints.mpr fun l hl => mem_avoidingLines.mp (independent hl) p hp
    exact ⟨Q, maximal, Or.inr (Or.inl lineSize), points,
      by simpa only [lines] using (Finset.Subset.rfl : L ⊆ L)⟩

end PnpResearch.PG3Maximal
