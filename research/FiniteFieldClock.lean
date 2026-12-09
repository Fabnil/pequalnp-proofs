import Mathlib

namespace PEqualNP.Research.FiniteFieldClock

/-- Counts on a complete line are fixed by their residue, except that
    both an empty line and a full line give residue zero. -/
theorem line_count_same_residue {p a b : ℕ}
    (ha : a ≤ p) (hb : b ≤ p) (hmod : a % p = b % p) :
    a = b ∨ (a = 0 ∨ a = p) ∧ (b = 0 ∨ b = p) := by
  by_cases aFull : a = p
  · by_cases bFull : b = p
    · exact Or.inl (aFull.trans bFull.symm)
    · have hb' : b < p := Nat.lt_of_le_of_ne hb bFull
      rw [aFull, Nat.mod_self, Nat.mod_eq_of_lt hb'] at hmod
      exact Or.inr ⟨Or.inr aFull, Or.inl hmod.symm⟩
  · have ha' : a < p := Nat.lt_of_le_of_ne ha aFull
    by_cases bFull : b = p
    · rw [bFull, Nat.mod_self, Nat.mod_eq_of_lt ha'] at hmod
      exact Or.inr ⟨Or.inl hmod, Or.inr bFull⟩
    · have hb' : b < p := Nat.lt_of_le_of_ne hb bFull
      rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at hmod
      exact Or.inl hmod

/-- The two possible nonzero ternary quadratic coefficients force the
    offset after completing the square. -/
theorem trit_square_offset :
    ∀ a c : ZMod 3, a ≠ 0 →
      (∀ y : ZMod 3, a * y ^ 2 + c = 0 ∨ a * y ^ 2 + c = 1) →
      c = (1 - a) / 2 := by
  have doubled : ∀ a c : ZMod 3, a ≠ 0 →
      (∀ y : ZMod 3, a * y ^ 2 + c = 0 ∨ a * y ^ 2 + c = 1) →
      c * 2 = 1 - a := by decide
  intro a c nonzero boolean
  exact (eq_div_iff (by decide : (2 : ZMod 3) ≠ 0)).mpr (doubled a c nonzero boolean)

/-- Two nonzero diagonal directions already give all ternary residues. -/
theorem trit_two_diagonals_surjective :
    ∀ a b : ZMod 3, a ≠ 0 → b ≠ 0 →
      ∀ c : ZMod 3, ∃ y z : ZMod 3, a * y ^ 2 + b * z ^ 2 = c := by decide

/-- The zero test of a nondegenerate quadratic form has no nonzero
    translation period. Only the polar expansion in one direction is needed. -/
theorem quadratic_zero_test_period_trivial
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : V → K) (B : V → V → K) (origin : Q 0 = 0)
    (expand : ∀ w v (a : K), Q (w + a • v) =
      Q w + a ^ 2 * Q v + a * B w v)
    (nondegenerate : ∀ v ≠ 0, ∃ w, B w v ≠ 0)
    (v : V) (preserves : ∀ w, Q (w + v) = 0 ↔ Q w = 0) : v = 0 := by
  by_contra hv
  have isotropic : Q v = 0 := by
    simpa using (preserves 0).mpr origin
  obtain ⟨w, pairing⟩ := nondegenerate v hv
  let a := -Q w / B w v
  have point : Q (w + a • v) = 0 := by
    rw [expand, isotropic]
    simp only [mul_zero, add_zero]
    dsimp [a]
    rw [div_mul_cancel₀ _ pairing, add_neg_cancel]
  have moved : Q ((w + a • v) + v) = 0 := (preserves _).mpr point
  have combine : w + a • v + v = w + (a + 1) • v := by simp [add_smul, add_assoc]
  rw [combine, expand, isotropic] at moved
  simp only [mul_zero, add_zero, add_mul, one_mul] at moved
  dsimp [a] at moved
  rw [div_mul_cancel₀ _ pairing, ← add_assoc, add_neg_cancel, zero_add] at moved
  exact pairing moved

end PEqualNP.Research.FiniteFieldClock

#print axioms PEqualNP.Research.FiniteFieldClock.line_count_same_residue
#print axioms PEqualNP.Research.FiniteFieldClock.trit_square_offset
#print axioms PEqualNP.Research.FiniteFieldClock.trit_two_diagonals_surjective
#print axioms PEqualNP.Research.FiniteFieldClock.quadratic_zero_test_period_trivial
