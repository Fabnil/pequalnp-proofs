import Mathlib

namespace VoteBatchBarrier

/-- The row-masking residue test. The hypotheses keep the expression in the
canonical residue interval. -/
theorem residue_threshold (q c W d ℓ τ t : ℤ)
    (hW : 0 < W) (hd : 0 ≤ d) (hdℓ : d ≤ ℓ)
    (ht : 0 ≤ t) (htW : t < W) (hτ : 1 ≤ τ) (hτW : τ ≤ W)
    (hroom : (ℓ + 1) * W ≤ c) (hcap : c + W ≤ q) :
    c ≤ (c + t - τ - W * d) % q ↔ d = 0 ∧ τ ≤ t := by
  have hlo : 0 ≤ c + t - τ - W * d := by
    have hh := mul_le_mul_of_nonneg_left hdℓ hW.le
    nlinarith
  have hhi : c + t - τ - W * d < q := by
    have hh := mul_nonneg hW.le hd
    linarith
  rw [Int.emod_eq_of_lt hlo hhi]
  constructor
  · intro he
    have hzero : d = 0 := by
      by_contra hn
      have hpos : 1 ≤ d := by omega
      have hWd : W ≤ W * d := by simpa using
        (mul_le_mul_of_nonneg_left hpos hW.le)
      linarith
    subst d
    exact ⟨rfl, by linarith⟩
  · rintro ⟨rfl, h⟩
    linarith

/-- Encode positive thresholds by subtracting one. The tests still distinguish
them, including the always-false final cutoff. -/
def thresholdTable {I J : Type*} {W : ℕ} (tau : I → J → Fin W)
    (i : I) (j : J) (t : Fin W) : Bool :=
  decide ((tau i j).val < t.val)

theorem thresholdTable_injective {I J : Type*} {W : ℕ} :
    Function.Injective (@thresholdTable I J W) := by
  intro a b eq
  funext i j
  apply Fin.ext
  rcases lt_trichotomy (a i j).val (b i j).val with h | h | h
  · have hc := congrFun (congrFun (congrFun eq i) j) (b i j)
    simp [thresholdTable, h] at hc
  · exact h
  · have hc := congrFun (congrFun (congrFun eq i) j) (a i j)
    simp [thresholdTable, h] at hc

theorem card_thresholdTable {I J : Type*} [Fintype I] [Fintype J] {W : ℕ} :
    Nat.card (Set.range (@thresholdTable I J W)) =
      W ^ (Fintype.card J * Fintype.card I) := by
  classical
  rw [Nat.card_congr (Equiv.ofInjective _ thresholdTable_injective).symm,
    Nat.card_eq_fintype_card]
  simp [← pow_mul]

end VoteBatchBarrier
