import PEqualNP.Outside.L_meta_28073

example :
∀ (n m : Nat) (A : Fin n → Fin m → Bool) (u : Fin n),
  (∃ i j, A i j = false) →
  ∀ (t s : Nat),
    let expanded := fun (i : Fin (n + t)) (j : Fin m) =>
      if h : i.val < n then A ⟨i.val, h⟩ j else A u j
    let extra := if ∃ (j : Fin m) (i : Fin n), A u j = true ∧ A i j = false
      then t else 0
    PEqualNP.Represents.RepSizeAtMost expanded s ↔
      ∃ b : Nat, PEqualNP.Represents.RepSizeAtMost A b ∧ b + extra ≤ s
:= PEqualNP.Outside.L_meta_28073

#print axioms PEqualNP.Outside.L_meta_28073
