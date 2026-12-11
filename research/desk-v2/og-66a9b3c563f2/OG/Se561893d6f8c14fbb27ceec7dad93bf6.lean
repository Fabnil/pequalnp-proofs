import Mathlib

namespace OG

theorem Se561893d6f8c14fbb27ceec7dad93bf6 :
    ∀ (m B : ℕ) (u v : Fin m → ℕ), 2 ≤ B →
      (∀ j, u j < B) → (∀ j, v j < B) →
      Finset.univ.sum (fun j : Fin m => u j * B ^ j.1) =
        Finset.univ.sum (fun j : Fin m => v j * B ^ j.1) → u = v := by
  intro m
  induction m with
  | zero =>
    intro B u v _ _ _ _
    exact funext (fun j => Fin.elim0 j)
  | succ m ih =>
    intro B u v hB hu hv hsum
    have split (w : Fin (m + 1) → ℕ) :
        (∑ j : Fin (m + 1), w j * B ^ j.val) =
          w 0 + B * (∑ j : Fin m, w j.succ * B ^ j.val) := by
      rw [Fin.sum_univ_succ, Finset.mul_sum]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [pow_succ]
      ac_rfl
    rw [split, split] at hsum
    have head := congrArg (fun z : ℕ => z % B) hsum
    simp only [Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (hu 0), Nat.mod_eq_of_lt (hv 0)] at head
    rw [head] at hsum
    have tail_sum := Nat.eq_of_mul_eq_mul_left (by omega : 0 < B) (Nat.add_left_cancel hsum)
    have tail := ih B (fun j => u j.succ) (fun j => v j.succ) hB
      (fun j => hu j.succ) (fun j => hv j.succ) tail_sum
    funext j
    exact Fin.cases head (fun j => congrFun tail j) j

end OG
