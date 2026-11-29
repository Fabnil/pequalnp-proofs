import PolicyPacking
import Mathlib.Data.Fintype.Powerset

namespace PEqualNP.ResolutionCover.Assignment

open scoped BigOperators

def permutationDistance {n : ℕ} (P Q : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter (fun i => P i ≠ Q i)).card

/-- A permutation in a Hamming ball is determined by its disagreement set
and its values on that set. -/
theorem permutation_ball_card_le {n : ℕ} (P : Equiv.Perm (Fin n)) (d : ℕ) :
    (Finset.univ.filter fun Q => permutationDistance P Q ≤ d).card ≤ 2 ^ n * (n + 1) ^ d := by
  classical
  let diff (Q : Equiv.Perm (Fin n)) := Finset.univ.filter (fun i => P i ≠ Q i)
  let ball : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter (fun Q => (diff Q).card ≤ d)
  let Supports := {T : Finset (Fin n) // T.card ≤ d}
  let Code := Σ T : Supports, ↥T.val → Fin n
  let encode (Q : ↥ball) : Code :=
    ⟨⟨diff Q.val, (Finset.mem_filter.mp Q.property).2⟩, fun i => Q.val i.val⟩
  let decode (a : Code) (i : Fin n) : Fin n :=
    if hi : i ∈ a.1.val then a.2 ⟨i, hi⟩ else P i
  have decoded (Q : ↥ball) : decode (encode Q) = (Q.val : Fin n → Fin n) := by
    funext i
    by_cases eq : P i = Q.val i <;> simp [decode, encode, diff, eq]
  have injective : Function.Injective encode := by
    intro Q R same
    apply Subtype.ext
    apply Equiv.ext
    intro i
    exact congrFun ((decoded Q).symm.trans ((congrArg decode same).trans (decoded R))) i
  have supports_bound : Fintype.card Supports ≤ 2 ^ n := by
    simpa only [Fintype.card_finset, Fintype.card_fin] using
      Fintype.card_le_of_injective (fun t : Supports => t.val) Subtype.val_injective
  have values_bound (T : Supports) : Fintype.card (↥T.val → Fin n) ≤ (n + 1) ^ d := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    exact (Nat.pow_le_pow_left (Nat.le_succ n) T.val.card).trans
      (Nat.pow_le_pow_right (Nat.zero_lt_succ n) T.property)
  change ball.card ≤ _
  calc
    ball.card ≤ Fintype.card Code := by
      simpa only [Fintype.card_coe] using Fintype.card_le_of_injective encode injective
    _ = ∑ T : Supports, Fintype.card (↥T.val → Fin n) := Fintype.card_sigma
    _ ≤ ∑ _ : Supports, (n + 1) ^ d := Finset.sum_le_sum fun T _ => values_bound T
    _ = Fintype.card Supports * (n + 1) ^ d := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id]
    _ ≤ 2 ^ n * (n + 1) ^ d := Nat.mul_le_mul_right _ supports_bound

end PEqualNP.ResolutionCover.Assignment
