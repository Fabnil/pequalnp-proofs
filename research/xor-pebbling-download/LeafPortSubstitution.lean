import Mathlib

namespace LeafPortSubstitution

abbrev Word := Bool × Bool

def parity (w : Word) : Bool := Bool.xor w.1 w.2

def Covers (S : Word → Prop) : Prop := ∀ b : Bool, ∃ w, S w ∧ parity w = b

def Tests {P : Type*} (R : P → Word → Prop) : Prop :=
  ∀ S : Word → Prop, Covers S ↔ ∀ p, ∃ w, S w ∧ R p w

private theorem bool_opposite_ne (b : Bool) : (!b) ≠ b := by cases b <;> decide

private theorem equals_of_not_opposite {a b : Bool} (h : a ≠ !b) : a = b := by
  cases a <;> cases b <;> simp_all

/-- Any one mode of a context-uniform substitution must contain a whole parity class. -/
theorem contains_class {P : Type*} {R : P → Word → Prop} (correct : Tests R) (p : P) :
    ∃ b : Bool, ∀ w, parity w = b → R p w := by
  classical
  by_contra obstruction
  have missing (b : Bool) : ∃ w, parity w = b ∧ ¬R p w := by
    by_contra absent
    apply obstruction
    refine ⟨b, fun w hw => ?_⟩
    by_contra fail
    exact absent ⟨w, hw, fail⟩
  obtain ⟨e, he, noEven⟩ := missing false
  obtain ⟨o, ho, noOdd⟩ := missing true
  let S : Word → Prop := fun w => w = e ∨ w = o
  have full : Covers S := by
    intro b
    cases b
    · exact ⟨e, Or.inl rfl, he⟩
    · exact ⟨o, Or.inr rfl, ho⟩
  obtain ⟨w, hw, accepted⟩ := (correct S).mp full p
  rcases hw with rfl | rfl
  · exact noEven accepted
  · exact noOdd accepted

/-- Testing all binary contexts requires exact equality and exact disequality modes. -/
theorem exact_modes {P : Type*} {R : P → Word → Prop} (correct : Tests R) :
    ∀ b : Bool, ∃ p, ∀ w, R p w ↔ parity w = b := by
  classical
  intro b
  let S : Word → Prop := fun w => parity w = !b
  have fails : ¬Covers S := by
    intro covers
    obtain ⟨w, hw, h⟩ := covers b
    exact bool_opposite_ne b (hw.symm.trans h)
  have rejection : ¬∀ p, ∃ w, S w ∧ R p w := fun h => fails ((correct S).mpr h)
  obtain ⟨p, reject⟩ := not_forall.mp rejection
  have only (w : Word) (h : R p w) : parity w = b :=
    equals_of_not_opposite fun opposite => reject ⟨w, opposite, h⟩
  obtain ⟨c, entire⟩ := contains_class correct p
  have hc : c = b := by
    have h := only (false, c) (entire (false, c) (by cases c <;> rfl))
    cases c <;> exact h
  exact ⟨p, fun w => ⟨only w, fun h => entire w (h.trans hc.symm)⟩⟩

def UnateFirst (R : Word → Prop) : Prop :=
  ∃ preferred : Bool, ∀ y, R (!preferred, y) → R (preferred, y)

theorem exact_parity_not_unate (b : Bool) : ¬UnateFirst (fun w => parity w = b) := by
  rintro ⟨preferred, admits⟩
  have h := admits (Bool.xor (!preferred) b)
  cases preferred <;> cases b <;> simp [parity] at h

theorem no_unate_replacement {P : Type*} {R : P → Word → Prop}
    (unate : ∀ p, UnateFirst (R p)) : ¬Tests R := by
  intro correct
  obtain ⟨p, exactEven⟩ := exact_modes correct false
  obtain ⟨preferred, monotone⟩ := unate p
  exact exact_parity_not_unate false ⟨preferred, fun y h =>
    (exactEven (preferred, y)).mp (monotone y ((exactEven (!preferred, y)).mpr h))⟩

end LeafPortSubstitution

#print axioms LeafPortSubstitution.exact_modes
#print axioms LeafPortSubstitution.no_unate_replacement
