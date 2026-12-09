import Mathlib

namespace PEqualNP.Research.CapCutValidation

/-- There are two letters, the identity and the upper cap at state one. -/
def step (cap : Bool) (s : Fin 3) : Fin 3 :=
  if cap then min s 1 else s

/-- The candidate cut labels all lower states and just the even,
nonterminal occurrences of the upper state. -/
def evenCut (horizon : ℕ) (time : ℕ) (s : Fin 3) : Prop :=
  s ≠ 2 ∨ (time < horizon ∧ Even time)

private theorem capped_not_top (s : Fin 3) : min s 1 ≠ 2 := by
  have leOne : min s (1 : Fin 3) ≤ 1 := min_le_right _ _
  intro h
  rw [h] at leOne
  exact (show ¬ (2 : Fin 3) ≤ 1 by decide) leOne

/-- The alternating labels are coherent precisely when there is a cap
at every even transition. -/
theorem evenCut_step_iff (cap : ℕ → Bool) (horizon : ℕ) :
    (∀ t < horizon, ∀ s, evenCut horizon t s →
      evenCut horizon (t + 1) (step (cap t) s)) ↔
    ∀ t < horizon, Even t → cap t = true := by
  constructor
  · intro closed t ht even
    by_contra hn
    have hb : cap t = false := by
      cases h : cap t <;> simp_all
    have out := closed t ht 2 (Or.inr ⟨ht, even⟩)
    have odd : ¬ Even (t + 1) := by
      rintro ⟨k, hk⟩
      obtain ⟨j, hj⟩ := even
      omega
    simp [evenCut, step, hb, odd] at out
  · intro all t ht s label
    rcases label with low | ⟨_, even⟩
    · apply Or.inl
      cases hs : cap t with
      | false => simpa [step, hs] using low
      | true => simpa [step, hs] using capped_not_top s
    · apply Or.inl
      simpa [step, all t ht even] using capped_not_top s

end PEqualNP.Research.CapCutValidation

#print axioms PEqualNP.Research.CapCutValidation.evenCut_step_iff
