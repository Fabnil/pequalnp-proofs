import LocalWidth

namespace PEqualNP.ResolutionCover

open PEqualNP.ProofComplexity

variable {J X Y : Type} [DecidableEq X] [DecidableEq Y]

/-- The clauses asking for exactly one row in a demanded fiber and zero in another fiber. -/
def fiberClauses (rows : Finset Y) (needed : Prop) : Set (Clause Y) :=
  {C | (needed ∧ C = rows.image (fun t => (t, true))) ∨
    (¬needed ∧ ∃ t ∈ rows, C = {(t, false)}) ∨
    (∃ t ∈ rows, ∃ u ∈ rows, t ≠ u ∧ C = {(t, false), (u, false)})}

def coverCNF (fiber : J → Finset Y) (needed : J → Prop) : Set (Clause Y) :=
  {C | ∃ j, C ∈ fiberClauses (fiber j) (needed j)}

theorem satisfies_fiber_iff (flags : Y → Bool) (rows : Finset Y) (needed : Prop)
    [Decidable needed] :
    Satisfies flags (fiberClauses rows needed) ↔
      (rows.filter (fun t => flags t = true)).card = if needed then 1 else 0 := by
  classical
  let chosen := rows.filter (fun t => flags t = true)
  have member (t : Y) : t ∈ chosen ↔ t ∈ rows ∧ flags t = true := Finset.mem_filter
  constructor
  · intro holds
    have upper : chosen.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro t ht u hu
      by_contra distinct
      have sat := holds {(t, false), (u, false)}
        (Or.inr (Or.inr ⟨t, ((member t).mp ht).1, u, ((member u).mp hu).1, distinct, rfl⟩))
      obtain ⟨l, inPair, value⟩ := sat
      simp only [Finset.mem_insert, Finset.mem_singleton] at inPair
      rcases inPair with rfl | rfl
      · rw [((member t).mp ht).2] at value
        exact Bool.noConfusion value
      · rw [((member u).mp hu).2] at value
        exact Bool.noConfusion value
    by_cases active : needed
    · have sat := holds _ (Or.inl ⟨active, rfl⟩)
      obtain ⟨l, hl, value⟩ := sat
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hl
      have positive := Finset.card_pos.mpr ⟨t, (member t).mpr ⟨ht, value⟩⟩
      rw [ite_eq_left active]
      exact le_antisymm upper positive
    · rw [ite_eq_right active]
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro t ht
      obtain ⟨l, hl, value⟩ := holds {(t, false)}
        (Or.inr (Or.inl ⟨active, t, ((member t).mp ht).1, rfl⟩))
      rw [Finset.mem_singleton.mp hl, ((member t).mp ht).2] at value
      exact Bool.noConfusion value
  · intro exactCount C hC
    change chosen.card = if needed then 1 else 0 at exactCount
    rcases hC with ⟨active, rfl⟩ | ⟨inactive, t, ht, rfl⟩ | ⟨t, ht, u, hu, distinct, rfl⟩
    · rw [ite_eq_left active] at exactCount
      obtain ⟨t, ht⟩ := Finset.card_pos.mp (show 0 < chosen.card by omega)
      exact ⟨(t, true), Finset.mem_image_of_mem _ ((member t).mp ht).1, ((member t).mp ht).2⟩
    · refine ⟨(t, false), Finset.mem_singleton_self _, ?_⟩
      rw [ite_eq_right inactive] at exactCount
      cases h : flags t
      · rfl
      · have hit := (member t).mpr ⟨ht, h⟩
        rw [Finset.card_eq_zero.mp exactCount] at hit
        exact (Finset.notMem_empty _ hit).elim
    · by_cases htFalse : flags t = false
      · exact ⟨(t, false), Finset.mem_insert_self _ _, htFalse⟩
      by_cases huFalse : flags u = false
      · exact ⟨(u, false), Finset.mem_insert_of_mem (Finset.mem_singleton_self _), huFalse⟩
      have upper : chosen.card ≤ 1 := by split at exactCount <;> omega
      have ht' : t ∈ chosen := (member t).mpr ⟨ht, Bool.eq_true_of_not_eq_false htFalse⟩
      have hu' : u ∈ chosen := (member u).mpr ⟨hu, Bool.eq_true_of_not_eq_false huFalse⟩
      exact (distinct (Finset.card_le_one.mp upper t ht' u hu')).elim

theorem satisfies_cover_iff (flags : Y → Bool) (fiber : J → Finset Y) (needed : J → Prop)
    [∀ j, Decidable (needed j)] :
    Satisfies flags (coverCNF fiber needed) ↔
      ∀ j, ((fiber j).filter (fun t => flags t = true)).card = if needed j then 1 else 0 := by
  constructor
  · intro ok j
    exact (satisfies_fiber_iff flags _ _).mp (fun C hC => ok C ⟨j, hC⟩)
  · rintro ok C ⟨j, hC⟩
    exact (satisfies_fiber_iff flags _ _).mpr (ok j) C hC

end PEqualNP.ResolutionCover
