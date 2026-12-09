import Mathlib

namespace PEqualNP.Research.OrderedSquareRank

abbrev State (α β : Type*) := α ×ₗ (β ×ₗ (β ×ₗ β))

local instance [DecidableEq α] [DecidableEq β] : DecidableEq (State α β) :=
  inferInstanceAs (DecidableEq (α × (β × (β × β))))

def state (a : α) (z u v : β) : State α β :=
  toLex (a, toLex (z, toLex (u, v)))

def gate [LE β] [OrderBot β] (half : β → Bool) (u z : β) : β :=
  if half u then z else ⊥

def step [LE β] [OrderBot β] (P : α → β) (half : β → Bool) (x : State α β) :
    State α β :=
  let (a, rest) := ofLex x
  let (z, tail) := ofLex rest
  let (u, _) := ofLex tail
  state a (P a) z (gate half u z)

@[simp] theorem step_state [LE β] [OrderBot β] (P : α → β) (half : β → Bool)
    (a : α) (z u v : β) :
    step P half (state a z u v) = state a (P a) z (gate half u z) := rfl

theorem step_mono [LinearOrder α] [LinearOrder β] [OrderBot β]
    (P : α → β) {half : β → Bool} (h : Monotone half) :
    Monotone (step P half) := by
  intro x y hxy
  rcases x with ⟨a, z, u, v⟩
  rcases y with ⟨a', z', u', v'⟩
  change state a z u v ≤ state a' z' u' v' at hxy
  change step P half (state a z u v) ≤ step P half (state a' z' u' v')
  rw [step_state, step_state]
  simp only [state, Prod.Lex.toLex_le_toLex] at hxy ⊢
  rcases hxy with ha | ⟨rfl, hz | ⟨rfl, hu | ⟨rfl, _⟩⟩⟩
  · exact Or.inl ha
  · exact Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl hz⟩⟩
  · refine Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, ?_⟩⟩⟩
    have hb := h hu.le
    cases h₁ : half u <;> cases h₂ : half u' <;>
      simp_all [gate]
    exact False.elim ((by decide : ¬(true ≤ false)) hb)
  · exact Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, le_rfl⟩⟩⟩

def squareOutput (P : α → β) (p : Σ _ : α, β) : State α β :=
  state p.1 (P p.1) (P p.1) p.2

theorem squareOutput_injective (P : α → β) :
    Function.Injective (squareOutput P) := by
  intro p q h
  have ha : p.1 = q.1 := congrArg (fun x => (ofLex x).1) h
  have hb : p.2 = q.2 := congrArg (fun x => (ofLex (ofLex (ofLex x).2).2).2) h
  exact Sigma.ext ha (heq_of_eq hb)

def choices [DecidableEq β] [LE β] [OrderBot β] (P : α → β) (a : α) : Finset β :=
  {⊥, P a}

theorem image_square [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [LE β] [OrderBot β]
    (P : α → β) {half : β → Bool} (surj : Function.Surjective half) :
    Finset.univ.image (fun x : State α β => step P half (step P half x)) =
      (Finset.univ.sigma (choices P)).image (squareOutput P) := by
  ext w
  simp only [Finset.mem_image, Finset.mem_univ, Finset.mem_sigma, true_and]
  constructor
  · rintro ⟨x, rfl⟩
    rcases x with ⟨a, z, u, v⟩
    change ∃ p, p.2 ∈ choices P p.1 ∧
      squareOutput P p = step P half (step P half (state a z u v))
    refine ⟨⟨a, gate half z (P a)⟩, ?_, rfl⟩
    cases hz : half z <;> simp [gate, hz, choices]
  · rintro ⟨⟨a, b⟩, hb, rfl⟩
    simp only [choices, Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl
    · obtain ⟨z, hz⟩ := surj false
      exact ⟨state a z ⊥ ⊥, by simp [squareOutput, gate, hz]⟩
    · obtain ⟨z, hz⟩ := surj true
      exact ⟨state a z ⊥ ⊥, by simp [squareOutput, gate, hz]⟩

theorem card_image_square_add_zero [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [LE β] [OrderBot β]
    (P : α → β) {half : β → Bool} (surj : Function.Surjective half) :
    (Finset.univ.image (fun x : State α β => step P half (step P half x))).card +
        (Finset.univ.filter fun a => P a = ⊥).card =
      2 * Fintype.card α := by
  rw [image_square P surj, Finset.card_image_of_injective _ (squareOutput_injective P)]
  rw [Finset.card_sigma, Finset.card_filter, ← Finset.sum_add_distrib]
  calc
    _ = ∑ _ : α, 2 := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases h : P a = ⊥
      · simp [choices, h]
      · simp [choices, h, Ne.symm h]
    _ = 2 * Fintype.card α := by simp [Nat.mul_comm]

end PEqualNP.Research.OrderedSquareRank

#print axioms PEqualNP.Research.OrderedSquareRank.step_mono
#print axioms PEqualNP.Research.OrderedSquareRank.image_square
#print axioms PEqualNP.Research.OrderedSquareRank.card_image_square_add_zero
