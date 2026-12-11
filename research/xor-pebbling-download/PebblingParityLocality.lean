import Mathlib

namespace PebblingParityLocality

variable {Vertex Value : Type}

def Active (internal : Vertex → Prop) (left right : Vertex → Vertex)
    (parity : Vertex → Bool) (v : Vertex) : Prop :=
  internal v ∧ parity v = false ∧ parity (left v) = true ∧ parity (right v) = true

/-- At fixed block parities, an active head's value can be selected independently
of other active heads, and its parents keep their values. -/
theorem eliminate_private_heads
    (internal : Vertex → Prop) (left right : Vertex → Vertex) (parity : Vertex → Bool)
    (unary : Vertex → Value → Prop) (allows : Vertex → Value → Value → Value → Prop) :
    (∃ assignment : Vertex → Value,
      (∀ v, unary v (assignment v)) ∧
        ∀ v, Active internal left right parity v →
          allows v (assignment (left v)) (assignment (right v)) (assignment v)) ↔
    ∃ outside : Vertex → Value,
      (∀ v, ¬ Active internal left right parity v → unary v (outside v)) ∧
        ∀ v, Active internal left right parity v →
          ∃ value, unary v value ∧ allows v (outside (left v)) (outside (right v)) value := by
  classical
  constructor
  · rintro ⟨assignment, hu, ha⟩
    exact ⟨assignment, fun v _ => hu v, fun v active => ⟨assignment v, hu v, ha v active⟩⟩
  · rintro ⟨outside, hu, ha⟩
    let assignment (v : Vertex) : Value :=
      if active : Active internal left right parity v then Classical.choose (ha v active)
      else outside v
    refine ⟨assignment, ?_, ?_⟩
    · intro v
      by_cases active : Active internal left right parity v
      · simpa only [assignment, dite_eq_left active] using (Classical.choose_spec (ha v active)).1
      · simpa only [assignment, dite_eq_right active] using hu v active
    · intro v active
      have leftInactive : ¬ Active internal left right parity (left v) := by
        intro hl
        have h := hl.2.1
        rw [active.2.2.1] at h
        exact Bool.noConfusion h
      have rightInactive : ¬ Active internal left right parity (right v) := by
        intro hr
        have h := hr.2.1
        rw [active.2.2.2] at h
        exact Bool.noConfusion h
      simpa only [assignment, dite_eq_left active, dite_eq_right leftInactive,
        dite_eq_right rightInactive] using
        (Classical.choose_spec (ha v active)).2

/-- A Boolean binary relation is the conjunction of the two-literal clauses
excluding its disallowed pairs. -/
theorem bool_relation_iff (allows : Bool → Bool → Prop) (x y : Bool) :
    allows x y ↔ ∀ a b, ¬ allows a b → x ≠ a ∨ y ≠ b := by
  constructor
  · intro h a b forbidden
    by_cases ha : x = a
    · right
      intro hb
      subst a
      subst b
      exact forbidden h
    · exact Or.inl ha
  · intro h
    by_contra missing
    rcases h x y missing with hx | hy
    · exact hx rfl
    · exact hy rfl

end PebblingParityLocality
