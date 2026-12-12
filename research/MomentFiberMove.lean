import Mathlib

open Finset

namespace MomentFiberMove

def bit (b : Bool) : ℤ := if b then 1 else 0

variable {X : Type*} [Fintype X]

theorem equal_score_forces_off_zero (p : X → ℤ) (z w : X → Bool)
    (hz : ∀ x, p x ≠ 0 → z x = decide (0 < p x))
    (hm : ∑ x, p x * bit (w x) = ∑ x, p x * bit (z x)) :
    ∀ x, p x ≠ 0 → w x = z x := by
  classical
  let gap (x : X) := p x * (bit (z x) - bit (w x))
  have sum0 : ∑ x, gap x = 0 := by
    simp only [gap, mul_sub, sum_sub_distrib, hm, sub_self]
  have hg : ∀ x, 0 ≤ gap x := by
    intro x
    by_cases h0 : p x = 0
    · simp [gap, h0]
    · by_cases hp : 0 < p x
      · have zt : z x = true := by simpa [hp] using hz x h0
        cases hw : w x <;> simp [gap, bit, zt, hw, hp.le]
      · have zf : z x = false := by simpa [hp] using hz x h0
        have pn : p x ≤ 0 := le_of_not_gt hp
        cases hw : w x <;> simp [gap, bit, zf, hw, pn]
  intro x hx
  have hx0 : gap x = 0 := by
    apply le_antisymm _ (hg x)
    rw [← sum0]
    exact single_le_sum (f := gap) (fun y _ => hg y) (mem_univ x)
  have delta : bit (z x) - bit (w x) = 0 :=
    (mul_eq_zero.mp hx0).resolve_left hx
  cases hz' : z x <;> cases hw : w x <;> simp_all [bit]

theorem signed_probe_le_hamming (s : X → ℤ) (hs : ∀ x, |s x| ≤ 1)
    (z w : X → Bool) :
    |∑ x, s x * (bit (w x) - bit (z x))| ≤
      ((univ.filter fun x => w x ≠ z x).card : ℤ) := by
  classical
  calc
    |∑ x, s x * (bit (w x) - bit (z x))| ≤
        ∑ x, |s x * (bit (w x) - bit (z x))| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, if w x ≠ z x then (1 : ℤ) else 0 := by
      apply sum_le_sum
      intro x _
      cases hw : w x <;> cases hz : z x <;> simp [bit, *]
    _ = _ := by
      rw [sum_ite, sum_const_zero, add_zero]
      simp

end MomentFiberMove
