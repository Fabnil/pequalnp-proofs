import Mathlib

open scoped BigOperators

namespace DenseCosetRepairBarrier

/-- The sparse unit-triangular equations force a terminal amplitude
which doubles once for every pair of auxiliary rows. -/
theorem forced_amplitude {R : Type*} [CommRing R] (L : ℕ)
    (s u v : ℕ → R) (c : R) (hbase : s 0 = c)
    (hsteps : ∀ i < L, u i + s i = 0 ∧ v i + s i = 0 ∧
      s (i + 1) + u i + v i = 0) :
    s L = (2 : R)^L * c := by
  have hexact : ∀ j ≤ L, s j = (2 : R)^j * c := by
    intro j
    induction j with
    | zero => intro _; simpa using hbase
    | succ j ih =>
        intro hj
        obtain ⟨hu, hv, hs⟩ := hsteps j (by omega)
        have hdouble : s (j + 1) = 2 * s j := by
          linear_combination hs - hu - hv
        rw [hdouble, ih (by omega), pow_succ]
        ring
  exact hexact L le_rfl

/-- The difference of the ordinary and guard-twisted moments reads
twice the moment on guard-one rows, regardless of the other rows. -/
theorem guarded_difference {X R : Type*} [Fintype X] [CommRing R]
    (guard : X → Bool) (h feature : X → R) :
    (∑ x, h x * feature x) -
      (∑ x, h x * (if guard x then -feature x else feature x)) =
      2 * ∑ x, if guard x then h x * feature x else 0 := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  cases guard x <;> simp [two_mul]

/-- A sign test on a head bit is the sum of all weights minus twice
the sum of the weights where that bit is set. -/
theorem sign_indicator {X R : Type*} [Fintype X] [CommRing R]
    (bit : X → Bool) (h : X → R) :
    (∑ x, h x * (if bit x then -1 else 1)) =
      (∑ x, h x) - 2 * ∑ x, if bit x then h x else 0 := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  cases bit x <;> simp [two_mul]

end DenseCosetRepairBarrier
