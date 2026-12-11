import PEqualNP.Defs.Base
import Mathlib.Tactic

theorem OG.S3300796a8a5a7389cb0ab4d722cd2249 :
    ∀ {α : Type} (e : α → List Bool) (f : List Bool → α), PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x) e f → ∃ t : ℕ, ∀ a : ℕ, t ≤ a → PEqualNP.Library.ComputableInTime (fun x : List Bool => x) e f (fun l : ℕ => 3^(a*2)*(l+1)^a) := by
  have polyBound (p : Polynomial ℕ) :
      ∃ C k : ℕ, ∀ l : ℕ, p.eval l ≤ C * (l + 1) ^ k := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨C, k, hC⟩ := hp
      obtain ⟨D, j, hD⟩ := hq
      refine ⟨C + D, max k j, fun l => ?_⟩
      rw [Polynomial.eval_add, Nat.add_mul]
      have hk := Nat.pow_le_pow_right (by omega : 0 < l + 1) (Nat.le_max_left k j)
      have hj := Nat.pow_le_pow_right (by omega : 0 < l + 1) (Nat.le_max_right k j)
      exact Nat.add_le_add ((hC l).trans (Nat.mul_le_mul_left C hk))
        ((hD l).trans (Nat.mul_le_mul_left D hj))
    | monomial k C =>
      refine ⟨C, k, fun l => ?_⟩
      rw [Polynomial.eval_monomial]
      exact Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.le_succ l) k)
  rintro α e f ⟨c⟩
  obtain ⟨C, k, h⟩ := polyBound c.time
  refine ⟨max C k, fun a ha => ⟨c.toTM2ComputableInTime, fun l => ?_⟩⟩
  change c.time.eval l ≤ 3 ^ (a * 2) * (l + 1) ^ a
  have hC : C ≤ a := (Nat.le_max_left C k).trans ha
  have hk : k ≤ a := (Nat.le_max_right C k).trans ha
  have scale : a ≤ 3 ^ (a * 2) :=
    (Nat.lt_pow_self (by decide : 1 < 3)).le.trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  exact (h l).trans (Nat.mul_le_mul (hC.trans scale)
    (Nat.pow_le_pow_right (by omega) hk))
