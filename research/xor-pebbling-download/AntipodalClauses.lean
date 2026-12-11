import Mathlib

namespace AntipodalClauses

def Sat {V : Type*} (clauses : Finset (Finset (V × Bool))) (x : V → Bool) : Prop :=
  ∀ C ∈ clauses, ∃ l ∈ C, x l.1 = l.2

/-- If every complementary pair of words meets the model set, any two
non-tautological clauses have a common signed literal. -/
theorem clauses_share_signed_literal {V : Type*} [DecidableEq V]
    (clauses : Finset (Finset (V × Bool)))
    (noTaut : ∀ C ∈ clauses, ∀ v : V, (v, true) ∈ C → (v, false) ∉ C)
    (cover : ∀ x : V → Bool, Sat clauses x ∨ Sat clauses (fun v => !x v))
    {C D : Finset (V × Bool)} (hC : C ∈ clauses) (hD : D ∈ clauses) :
    ∃ l, l ∈ C ∧ l ∈ D := by
  classical
  by_contra no
  let x (v : V) : Bool := decide ((v, false) ∈ C ∨ (v, true) ∈ D)
  have falseC (l : V × Bool) (hl : l ∈ C) : x l.1 ≠ l.2 := by
    obtain ⟨v, b⟩ := l
    cases b with
    | false => simp [x, hl]
    | true =>
      have hc := noTaut C hC v hl
      have hd : (v, true) ∉ D := fun hv => no ⟨_, hl, hv⟩
      simp [x, hc, hd]
  have trueD (l : V × Bool) (hl : l ∈ D) : x l.1 = l.2 := by
    obtain ⟨v, b⟩ := l
    cases b with
    | false =>
      have hc : (v, false) ∉ C := fun hv => no ⟨_, hv, hl⟩
      have hd : (v, true) ∉ D := fun hv => (noTaut D hD v hv) hl
      simp [x, hc, hd]
    | true => simp [x, hl]
  rcases cover x with h | h
  · obtain ⟨l, hl, ht⟩ := h C hC
    exact falseC l hl ht
  · obtain ⟨l, hl, ht⟩ := h D hD
    have same := trueD l hl
    rw [← same] at ht
    cases x l.1 <;> simp_all

end AntipodalClauses

#print axioms AntipodalClauses.clauses_share_signed_literal
