import Mathlib

namespace IndexedRowComparison

/-- For each variable, keep just the comparisons on bags that contain it. -/
def LocalComparison {Bag V : Type*} (owns : Bag → V → Prop)
    (compares : Bag → Bag → Prop) (v : V) (b c : Bag) : Prop :=
  compares b c ∧ owns b v ∧ owns c v

/-- Sparse comparisons suffice when the bags containing each column are
    connected by comparisons preserving membership in that column. -/
theorem gluing_iff_sparseComparisons {Bag V I : Type*}
    (owns : Bag → V → Prop) (compares : Bag → Bag → Prop)
    (table : Bag → V → I → Bool) (align : Bag → I → I)
    (connected : ∀ v b c, owns b v → owns c v →
      Relation.ReflTransGen (LocalComparison owns compares v) b c) :
    (∃ common : V → I → Bool,
      ∀ b v, owns b v → ∀ i, common v i = table b v (align b i)) ↔
      ∀ v b c, LocalComparison owns compares v b c → ∀ i,
        table b v (align b i) = table c v (align c i) := by
  classical
  constructor
  · rintro ⟨common, h⟩ v b c hbc i
    exact (h b v hbc.2.1 i).symm.trans (h c v hbc.2.2 i)
  · intro agreement
    let common (v : V) (i : I) :=
      if h : ∃ b, owns b v then table (Classical.choose h) v (align (Classical.choose h) i)
      else false
    have along (v : V) (i : I) {b c : Bag}
        (path : Relation.ReflTransGen (LocalComparison owns compares v) b c) :
        table b v (align b i) = table c v (align c i) := by
      induction path with
      | refl => rfl
      | tail _ edge ih => exact ih.trans (agreement v _ _ edge i)
    refine ⟨common, fun b v hb i => ?_⟩
    have hBag : ∃ c, owns c v := ⟨b, hb⟩
    rw [show common v i = table (Classical.choose hBag) v (align (Classical.choose hBag) i) by
      simp [common, hBag]]
    exact along v i (connected v _ b (Classical.choose_spec hBag) hb)

/-- One unary bag per variable serves as the hub of its comparisons. -/
theorem connectedByColumnHubs {Bag V : Type*} (owns : Bag → V → Prop)
    (compares : Bag → Bag → Prop)
    (hub : ∀ v, ∃ c, owns c v ∧ ∀ b, owns b v → b = c ∨ (compares b c ∧ compares c b)) :
    ∀ v b c, owns b v → owns c v →
      Relation.ReflTransGen (LocalComparison owns compares v) b c := by
  intro v b c hb hc
  obtain ⟨d, hd, links⟩ := hub v
  have left : Relation.ReflTransGen (LocalComparison owns compares v) b d := by
    rcases links b hb with h | h
    · subst b
      exact .refl
    · exact .single ⟨h.1, hb, hd⟩
  have right : Relation.ReflTransGen (LocalComparison owns compares v) d c := by
    rcases links c hc with h | h
    · subst c
      exact .refl
    · exact .single ⟨h.2, hd, hc⟩
  exact left.trans right

end IndexedRowComparison
