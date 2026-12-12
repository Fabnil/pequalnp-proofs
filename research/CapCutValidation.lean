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

/-- In the selected block the upper label is one at even slots.
Before that block it is always one; afterward it is always zero. -/
def blockLabel (chosen block : ℕ) (odd : Bool) : Prop :=
  block < chosen ∨ (block = chosen ∧ odd = false)

theorem blockLabel_drop_iff (chosen block next : ℕ) (odd : Bool)
    (advance : if odd then block ≤ next ∧ next ≤ block + 1 else next = block) :
    (blockLabel chosen block odd ∧ ¬ blockLabel chosen next (!odd)) ↔
      (block = chosen ∧ odd = false) := by
  cases odd <;> simp [blockLabel] at advance ⊢ <;> omega

/-- A drop with an unused field certifies the universal condition on that field. -/
theorem drop_with_unused_field_forces_good {X Y : Type*} {k : ℕ}
    (check : X → Y → Bool) (label : X → (Fin k → Y) → Bool → Bool)
    (x : X) (fields : Fin k → Y) (j : Fin k)
    (dropLeft : label x fields false = true) (dropRight : label x fields true = false)
    (unchanged : ∀ y odd, label x (Function.update fields j y) odd = label x fields odd)
    (propagate : ∀ v, (∃ i, check x (v i) = false) →
      label x v false = true → label x v true = true) :
    ∀ y, check x y = true := by
  intro y
  cases result : check x y with
  | true => rfl
  | false =>
    have failure : ∃ i, check x (Function.update fields j y i) = false :=
      ⟨j, by simpa using result⟩
    have survives := propagate _ failure ((unchanged y false).trans dropLeft)
    simp [unchanged, dropRight] at survives

end PEqualNP.Research.CapCutValidation

#print axioms PEqualNP.Research.CapCutValidation.evenCut_step_iff
#print axioms PEqualNP.Research.CapCutValidation.blockLabel_drop_iff
#print axioms PEqualNP.Research.CapCutValidation.drop_with_unused_field_forces_good
