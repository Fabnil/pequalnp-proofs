import Mathlib

namespace PEqualNP.Research.OrderedTwoStepCollision

abbrev State (β : Type*) := β ×ₗ (β ×ₗ β)

def state (z u v : β) : State β :=
  toLex (z, toLex (u, v))

def gate [LE β] [OrderBot β] (half : β → Bool) (u z : β) : β :=
  if half u then z else ⊥

def step [LE β] [OrderBot β] (half : β → Bool) (p : β) (x : State β) : State β :=
  let (z, rest) := ofLex x
  let (u, _) := ofLex rest
  state p z (gate half u z)

@[simp] theorem step_state [LE β] [OrderBot β] (half : β → Bool) (p z u v : β) :
    step half p (state z u v) = state p z (gate half u z) := rfl

theorem step_mono [LinearOrder β] [OrderBot β]
    {half : β → Bool} (monotone_half : Monotone half) (p : β) :
    Monotone (step half p) := by
  intro x y hxy
  rcases x with ⟨z, u, v⟩
  rcases y with ⟨z', u', v'⟩
  change state z u v ≤ state z' u' v' at hxy
  change step half p (state z u v) ≤ step half p (state z' u' v')
  rw [step_state, step_state]
  simp only [state, Prod.Lex.toLex_le_toLex] at hxy ⊢
  refine Or.inr ⟨trivial, ?_⟩
  rcases hxy with hz | ⟨rfl, hu | ⟨rfl, _⟩⟩
  · exact Or.inl hz
  · refine Or.inr ⟨rfl, ?_⟩
    have hh := monotone_half hu.le
    cases h₁ : half u <;> cases h₂ : half u' <;> simp_all [gate]
    exact False.elim ((by decide : ¬ (true ≤ false)) hh)
  · exact Or.inr ⟨rfl, le_rfl⟩

theorem two_step_collision_iff [LE β] [OrderBot β]
    {half : β → Bool} {lo hi : β} (lo_half : half lo = false) (hi_half : half hi = true)
    (p q u v : β) :
    step half q (step half p (state lo u v)) =
      step half q (step half p (state hi u v)) ↔ p = ⊥ := by
  simp only [step_state, gate, lo_half, hi_half, Bool.false_eq_true,
    ite_false, ite_true]
  constructor
  · intro h
    exact (congrArg (fun x => (ofLex (ofLex x).2).2) h).symm
  · rintro rfl
    rfl

def sign (bit : Bool) : ℤ := if bit then -1 else 1

theorem eliminate_pair (a b c : Bool) :
    sign c + sign (b ^^ c) + sign (a ^^ c) + sign (true ^^ a ^^ b ^^ c) =
      2 * sign ((a && b) ^^ c) := by
  cases a <;> cases b <;> cases c <;> decide

end PEqualNP.Research.OrderedTwoStepCollision

#print axioms PEqualNP.Research.OrderedTwoStepCollision.step_mono
#print axioms PEqualNP.Research.OrderedTwoStepCollision.two_step_collision_iff
#print axioms PEqualNP.Research.OrderedTwoStepCollision.eliminate_pair
