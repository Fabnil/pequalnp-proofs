import Mathlib

namespace PEqualNP.Research.BoundedClockInsertion

private theorem advance (n : ℕ) (f : ℕ → ℕ)
    (strictStep : ∀ i, i + 2 < 2 * n → f i < f (i + 2))
    (i k : ℕ) (valid : i + 2 * k < 2 * n) :
    f i + k ≤ f (i + 2 * k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have earlier : i + 2 * k < 2 * n := by omega
    have first := ih earlier
    have next := strictStep (i + 2 * k) (by omega)
    have end_eq : i + 2 * k + 2 = i + 2 * (k + 1) := by omega
    rw [end_eq] at next
    omega

/-- An ordered map that fits twice as many points into a block and
    never identifies three points must be the exact two-to-one shift. -/
theorem ordered_halving (n : ℕ) (f : ℕ → ℕ)
    (ordered : ∀ i j, i ≤ j → j < 2 * n → f i ≤ f j)
    (fits : ∀ i < 2 * n, f i < n)
    (noTriple : ∀ i, i + 2 < 2 * n → ¬ (f i = f (i + 2)))
    (i : ℕ) (valid : i < 2 * n) :
    f i = i / 2 := by
  have strictStep (j : ℕ) (hj : j + 2 < 2 * n) : f j < f (j + 2) :=
    lt_of_le_of_ne (ordered j (j + 2) (by omega) hj) (noTriple j hj)
  have split : i % 2 + 2 * (i / 2) = i := by omega
  have lower := advance n f strictStep (i % 2) (i / 2) (by omega)
  rw [split] at lower
  have kl : i / 2 < n := by omega
  have upper := advance n f strictStep i (n - 1 - i / 2) (by omega)
  have bound := fits (i + 2 * (n - 1 - i / 2)) (by omega)
  omega

/-- Once two parents have merged, refinement with two output children
    and fibres of size at most two resets the next bit on both parents. -/
theorem two_merged_parents_reset (f : ℕ → ℕ)
    (ordered : ∀ i j, i ≤ j → j < 4 → f i ≤ f j)
    (fits : ∀ i < 4, f i < 2)
    (noTriple : ∀ i, i + 2 < 4 → ¬ (f i = f (i + 2))) :
    f 0 = f 1 ∧ f 2 = f 3 := by
  have h := ordered_halving 2 f ordered fits noTriple
  exact ⟨(h 0 (by decide)).trans (h 1 (by decide)).symm,
    (h 2 (by decide)).trans (h 3 (by decide)).symm⟩

end PEqualNP.Research.BoundedClockInsertion

#print axioms PEqualNP.Research.BoundedClockInsertion.ordered_halving
#print axioms PEqualNP.Research.BoundedClockInsertion.two_merged_parents_reset
