import Mathlib

namespace PEqualNP.Research.CubicFibreModes

private theorem mapsToZero
    {V W I : Type*} [AddCommGroup V] [AddCommGroup W]
    (projection : V →+ W) (f : I → V) (first : I)
    (align : ∀ i, f first ≠ 0 → f i ≠ 0 → f i = f first)
    (firstZero : projection (f first) = 0)
    (firstMoves : f first ≠ 0) (i : I) :
    projection (f i) = 0 := by
  by_cases hi : f i = 0
  · simp [hi]
  · rw [align i firstMoves hi, firstZero]

/-- If one of the last three clock cells has a state slope below the first
remaining label's permitted prefix, that label is constant on all three cells.
The three slope lists sum to zero, and any two moving labels in a cell have
the same slope. -/
theorem earliest_slope_vanishes
    {V W I : Type*} [AddCommGroup V] [AddCommGroup W]
    (projection : V →+ W) (f g h : I → V) (first i : I)
    (balance : ∀ j, f j + g j + h j = 0)
    (fAlign : ∀ j, f first ≠ 0 → f j ≠ 0 → f j = f first)
    (gAlign : ∀ j, g first ≠ 0 → g j ≠ 0 → g j = g first)
    (hAlign : ∀ j, h first ≠ 0 → h j ≠ 0 → h j = h first)
    (fZero : projection (f first) = 0)
    (gZero : projection (g first) = 0)
    (hZero : projection (h first) = 0)
    (usesLater : projection (f i) ≠ 0) :
    f first = 0 ∧ g first = 0 ∧ h first = 0 := by
  have fVan : f first = 0 := by
    by_contra hf
    exact usesLater (mapsToZero projection f first fAlign fZero hf i)
  have gVan : g first = 0 := by
    by_contra hg
    have hh : h first ≠ 0 := by
      intro hZero'
      apply hg
      simpa [fVan, hZero'] using balance first
    have imageSum := congrArg projection (balance i)
    simp [mapsToZero projection g first gAlign gZero hg i,
      mapsToZero projection h first hAlign hZero hh i] at imageSum
    exact usesLater imageSum
  have hVan : h first = 0 := by
    simpa [fVan, gVan] using balance first
  exact ⟨fVan, gVan, hVan⟩

private theorem thirdAdvance (n : ℕ) (f : ℕ → ℕ)
    (step : ∀ i, i + 3 < 3 * n → f i < f (i + 3))
    (i k : ℕ) (valid : i + 3 * k < 3 * n) :
    f i + k ≤ f (i + 3 * k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have previous := ih (by omega)
    have later := step (i + 3 * k) (by omega)
    rw [show i + 3 * k + 3 = i + 3 * (k + 1) by omega] at later
    omega

/-- Saturation with three inputs per output forces ordered thirding. -/
theorem ordered_thirding (n : ℕ) (f : ℕ → ℕ)
    (ordered : ∀ i j, i ≤ j → j < 3 * n → f i ≤ f j)
    (fits : ∀ i < 3 * n, f i < n)
    (noFour : ∀ i, i + 3 < 3 * n → f i ≠ f (i + 3))
    (i : ℕ) (valid : i < 3 * n) : f i = i / 3 := by
  have step (j : ℕ) (hj : j + 3 < 3 * n) : f j < f (j + 3) :=
    lt_of_le_of_ne (ordered j (j + 3) (by omega) hj) (noFour j hj)
  have split : i % 3 + 3 * (i / 3) = i := by omega
  have lower := thirdAdvance n f step (i % 3) (i / 3) (by omega)
  rw [split] at lower
  have upper := thirdAdvance n f step i (n - 1 - i / 3) (by omega)
  have bound := fits (i + 3 * (n - 1 - i / 3)) (by omega)
  omega

private def thirdParityCount (n : ℕ) : ℕ :=
  ((Finset.range n).filter (fun v => v / 3 % 2 = 1)).card

private theorem thirdParityCount_eq (n : ℕ) :
    thirdParityCount n = 3 * (n / 6) + (n % 6 - 3) := by
  induction n with
  | zero => simp [thirdParityCount]
  | succ n ih =>
    have absent : n ∉ (Finset.range n).filter (fun v => v / 3 % 2 = 1) := by
      simp
    by_cases keep : n / 3 % 2 = 1
    · have count : thirdParityCount (n + 1) = thirdParityCount n + 1 := by
        simp [thirdParityCount, Finset.range_add_one, Finset.filter_insert, keep,
          Finset.card_insert_of_notMem absent]
      rw [count, ih]
      omega
    · have count : thirdParityCount (n + 1) = thirdParityCount n := by
        simp [thirdParityCount, Finset.range_add_one, Finset.filter_insert, keep]
      rw [count, ih]
      omega

private theorem power_two_residue (r : ℕ) :
    2 ^ (r + 2) % 12 = 4 ∨ 2 ^ (r + 2) % 12 = 8 := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [show r + 1 + 2 = r + 2 + 1 by omega, pow_succ, Nat.mul_mod]
    rcases ih with residue | residue
    · right
      norm_num [residue]
    · left
      norm_num [residue]

/-- The truth table of the low bit of division by three on a binary cube
with at least two input bits has odd cardinality of ones. -/
theorem odd_divide_three_low_bit (r : ℕ) (hr : 2 ≤ r) :
    ((Finset.range (2 ^ r)).filter (fun v => v / 3 % 2 = 1)).card % 2 = 1 := by
  change (thirdParityCount (2 ^ r)) % 2 = 1
  have exponent : r - 2 + 2 = r := by omega
  have residues := power_two_residue (r - 2)
  rw [exponent] at residues
  rw [thirdParityCount_eq]
  omega

end PEqualNP.Research.CubicFibreModes

#print axioms PEqualNP.Research.CubicFibreModes.earliest_slope_vanishes
#print axioms PEqualNP.Research.CubicFibreModes.ordered_thirding
#print axioms PEqualNP.Research.CubicFibreModes.odd_divide_three_low_bit
