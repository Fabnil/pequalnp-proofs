import Mathlib

namespace BalanceExchange

def CanTurn {α Phase : Type*} (sign : Phase → α → Bool) (a b : α) : Prop :=
  ∃ phase, sign phase a ≠ sign phase b

theorem cut_turn_of_conflict {α Phase : Type*} (sign : Phase → α → Bool)
    (hturn : ∀ a b, CanTurn sign a b ↔ a ≠ b) (a b c d : α)
    (hab : CanTurn sign a b)
    (hconflict : ¬∃ phase, sign phase a ≠ sign phase b ∧ sign phase c ≠ sign phase d) :
    CanTurn sign b c ∨ CanTurn sign d a := by
  classical
  by_contra h
  have hbc : b = c := not_ne_iff.mp fun hne => h (Or.inl ((hturn b c).2 hne))
  have hda : d = a := not_ne_iff.mp fun hne => h (Or.inr ((hturn d a).2 hne))
  obtain ⟨phase, hp⟩ := hab
  exact hconflict ⟨phase, hp, by simpa [← hbc, hda] using Ne.symm hp⟩

def R5 (x : Fin 5 → Bool) : Bool :=
  let a : ℤ := (x 0).toNat
  let b : ℤ := (x 1).toNat
  let c : ℤ := (x 2).toNat
  (a + b - c).natAbs == (x 3).toNat + (x 4).toNat

def r5WitnessX (i : Fin 5) : Bool := i == 2 || i == 3

def r5WitnessY (i : Fin 5) : Bool := i != 2

def r5Toggle (x : Fin 5 → Bool) (i j k : Fin 5) : Bool :=
  if k == i || k == j then !x k else x k

theorem r5_fails_exchange :
    R5 r5WitnessX = true ∧ R5 r5WitnessY = true ∧
    r5WitnessX 4 ≠ r5WitnessY 4 ∧
    ∀ j, r5WitnessX j ≠ r5WitnessY j → R5 (r5Toggle r5WitnessX 4 j) = false := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro j
  fin_cases j <;> decide

end BalanceExchange
