import Mathlib

namespace RareMomentAmplifier

def selectors : Fin 65 → Finset (Fin 10) :=
  ![{0, 4, 8, 9}, {0, 4, 6, 8}, {0, 3, 6, 8}, {0, 6, 7, 8},
    {2, 6, 7, 8}, {5, 6, 7, 8}, {1, 5, 6, 8}, {0, 1, 5, 8},
    {1, 3, 5, 8}, {1, 3, 4, 8}, {1, 3, 8, 9}, {1, 2, 3, 9},
    {0, 1, 2, 3}, {0, 1, 2, 5}, {0, 1, 4, 5}, {0, 1, 5, 9},
    {0, 3, 5, 9}, {0, 5, 8, 9}, {0, 5, 6, 9}, {2, 5, 6, 9},
    {2, 6, 8, 9}, {3, 6, 8, 9}, {3, 4, 6, 9}, {1, 4, 6, 9},
    {1, 2, 4, 6}, {0, 1, 4, 6}, {0, 4, 6, 7}, {0, 4, 7, 9},
    {0, 2, 7, 9}, {0, 7, 8, 9}, {0, 1, 8, 9}, {0, 1, 6, 9},
    {1, 6, 7, 9}, {5, 6, 7, 9}, {4, 5, 6, 7}, {3, 4, 6, 7},
    {3, 4, 7, 8}, {3, 4, 7, 9}, {3, 5, 7, 9}, {2, 3, 5, 9},
    {2, 3, 4, 9}, {2, 4, 8, 9}, {4, 5, 8, 9}, {5, 7, 8, 9},
    {1, 5, 8, 9}, {1, 2, 5, 9}, {1, 2, 7, 9}, {1, 4, 7, 9},
    {1, 4, 7, 8}, {0, 4, 7, 8}, {0, 4, 5, 8}, {0, 3, 4, 5},
    {0, 3, 5, 6}, {0, 5, 6, 7}, {0, 1, 5, 7}, {1, 3, 5, 7},
    {1, 2, 3, 7}, {1, 2, 7, 8}, {0, 1, 2, 7}, {1, 2, 6, 7},
    {1, 2, 5, 6}, {2, 3, 5, 6}, {2, 3, 6, 7}, {0, 2, 3, 7},
    {2, 3, 4, 7}]

theorem selector_card : ∀ i, (selectors i).card = 4 := by decide

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem selectors_injective : Function.Injective selectors := by decide

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem adjacent_union (i : Fin 64) (j : Fin 65) :
    selectors j ⊆ selectors i.castSucc ∪ selectors i.succ ↔
      j = i.castSucc ∨ j = i.succ := by
  have checked : ∀ a : Fin 64, ∀ b : Fin 65,
      selectors b ⊆ selectors a.castSucc ∪ selectors a.succ ↔
        b = a.castSucc ∨ b = a.succ := by decide
  exact checked i j

/-- The three calibration rows on the four carrier columns. -/
def Calibrated (w : Fin 4 → ℤ) : Prop :=
  w 0 + w 1 = 0 ∧ w 0 + w 2 = 0 ∧ w 1 + w 2 + w 3 = 0

theorem calibrated_values (w : Fin 4 → ℤ) (h : Calibrated w) :
    w 1 = -w 0 ∧ w 2 = -w 0 ∧ w 3 = 2 * w 0 := by
  rcases h with ⟨h₁, h₂, h₃⟩
  exact ⟨by linarith, by linarith, by linarith⟩

theorem relay_amplifies (w : ℕ → Fin 4 → ℤ) {length : ℕ}
    (calibrated : ∀ i ≤ length, Calibrated (w i))
    (relay : ∀ i < length, w (i + 1) 0 + w i 3 = 0) :
    ∀ i ≤ length, w i 0 = (-2) ^ i * w 0 0 := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro hi
    have hp : i ≤ length := Nat.le_of_succ_le hi
    have hr := relay i (Nat.lt_of_succ_le hi)
    rw [(calibrated_values (w i) (calibrated i hp)).2.2, ih hp] at hr
    rw [pow_succ]
    linarith

theorem normalized_output (w : ℕ → Fin 4 → ℤ) {length : ℕ}
    (calibrated : ∀ i ≤ length, Calibrated (w i))
    (relay : ∀ i < length, w (i + 1) 0 + w i 3 = 0) (first : w 0 0 = 1) :
    |w length 3| = 2 ^ (length + 1) := by
  rw [(calibrated_values (w length) (calibrated length le_rfl)).2.2,
    relay_amplifies w calibrated relay length le_rfl, first, mul_one, abs_mul,
    abs_pow, show |(-2 : ℤ)| = 2 by norm_num, show |(2 : ℤ)| = 2 by norm_num,
    pow_succ, mul_comm]

/-- A sign-normalized final output survives all possible earlier terms. -/
theorem last_term_mass (past : ℕ → ℤ) (length : ℕ)
    (bounds : ∀ i < length, -(2 : ℤ) ^ i ≤ past i) :
    (2 : ℤ) ^ length + 1 ≤ 2 ^ (length + 1) + ∑ i ∈ Finset.range length, past i := by
  have earlier : 1 - (2 : ℤ) ^ length ≤ ∑ i ∈ Finset.range length, past i := by
    induction length with
    | zero => simp
    | succ length ih =>
      rw [Finset.sum_range_succ, pow_succ]
      have hp := bounds length (Nat.lt_succ_self length)
      have hs := ih fun i hi => bounds i (Nat.lt_trans hi (Nat.lt_succ_self length))
      linarith
  rw [pow_succ]
  linarith

end RareMomentAmplifier
