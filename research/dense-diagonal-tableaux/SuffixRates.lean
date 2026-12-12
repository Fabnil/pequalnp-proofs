import PEqualNP.MetaComplexity.Helpers.Hardwire

namespace PEqualNP.DenseTableauDiagonal

open PEqualNP.MetaComplexity (HasCircuitSize)
open PEqualNP.MetaComplexity.Helpers (hardwire_max hasCircuitSize_mono)

/-- Circuits of arbitrarily small exponential rate on unboundedly many lengths. -/
def SmallOften (width : ℕ → ℕ)
    (value : (n : ℕ) → (Fin (width n) → Bool) → Bool) : Prop :=
  ∀ r : ℕ, 0 < r → ∀ cutoff : ℕ, ∃ n ≥ cutoff,
    HasCircuitSize (width n) (value n) (2 ^ (n / r))

/-- A common set of good lengths for all tables at each such length. -/
def AllTablesSmallOften (inputs width : ℕ → ℕ)
    (value : (n : ℕ) → (Fin (inputs n) → Bool) → (Fin (width n) → Bool) → Bool) : Prop :=
  ∀ r : ℕ, 0 < r → ∀ cutoff : ℕ, ∃ n ≥ cutoff,
    ∀ x, HasCircuitSize (width n) (value n x) (2 ^ (n / r))

private theorem rate_floor (a m r : ℕ) (apos : 0 < a) (large : a ≤ m) :
    m / (2 * a * r) ≤ (m / a) / r := by
  have hone : 1 ≤ m / a := (Nat.le_div_iff_mul_le apos).2 (by simpa using large)
  have hrem : m % a ≤ a * (m / a) :=
    le_trans (Nat.mod_lt m apos).le (by simpa using Nat.mul_le_mul_left a hone)
  have htotal : m ≤ (2 * a) * (m / a) := by
    calc
      m = m % a + a * (m / a) := (Nat.mod_add_div m a).symm
      _ ≤ a * (m / a) + a * (m / a) := Nat.add_le_add_right hrem _
      _ = (2 * a) * (m / a) := by ring
  calc
    m / (2 * a * r) ≤ ((2 * a) * (m / a)) / ((2 * a) * r) := Nat.div_le_div_right htotal
    _ = (m / a) / r := Nat.mul_div_mul_left _ _ (by positivity)

/-- If one oracle family covers every source length, fixing its suffix gives a common
subsequence for all target functions at the rescaled lengths. -/
theorem allTablesSmallOften_of_suffix
    (scale : ℕ) (scale_pos : 0 < scale) (start : ℕ) (inputs width padding : ℕ → ℕ)
    (table : (n : ℕ) → (Fin (inputs n) → Bool) → (Fin (width n) → Bool) → Bool)
    (oracle : (m : ℕ) → (Fin (width (m / scale) + padding m) → Bool) → Bool)
    (suffix : (m : ℕ) → (Fin (inputs (m / scale)) → Bool) → Fin (padding m) → Bool)
    (hvalue : ∀ m, start ≤ m → ∀ x u,
      oracle m (Fin.append u (suffix m x)) = table (m / scale) x u)
    (easy : SmallOften (fun m => width (m / scale) + padding m) oracle) :
    AllTablesSmallOften inputs width table := by
  intro r rpos cutoff
  obtain ⟨m, large, hsize⟩ :=
    easy (2 * scale * r) (by positivity) (max (max cutoff 1 * scale) start)
  have hproduct : max cutoff 1 * scale ≤ m := le_trans (le_max_left _ _) large
  have hcut : max cutoff 1 ≤ m / scale := (Nat.le_div_iff_mul_le scale_pos).2 hproduct
  have hscale : scale ≤ m := le_trans (by
    simpa using Nat.mul_le_mul_right scale (le_max_right cutoff 1)) hproduct
  refine ⟨m / scale, le_trans (le_max_left _ _) hcut, ?_⟩
  intro x
  have bounded := hardwire_max (width (m / scale)) (padding m) (oracle m) (suffix m x)
    (2 ^ (m / (2 * scale * r))) hsize
  have hpos : 0 < (2 : ℕ) ^ (m / (2 * scale * r)) := by positivity
  rw [max_eq_left hpos] at bounded
  have hfun : (fun u => oracle m (Fin.append u (suffix m x))) = table (m / scale) x :=
    funext (hvalue m (le_trans (le_max_right _ _) large) x)
  rw [hfun] at bounded
  exact hasCircuitSize_mono (Nat.pow_le_pow_right (by decide) (rate_floor scale m r scale_pos hscale)) bounded

/-- The same restriction argument for a single family, allowing finite exceptions
before the encoded tables are correct. -/
theorem smallOften_of_suffix
    (scale : ℕ) (scale_pos : 0 < scale) (start : ℕ) (width padding : ℕ → ℕ)
    (value : (n : ℕ) → (Fin (width n) → Bool) → Bool)
    (oracle : (m : ℕ) → (Fin (width (m / scale) + padding m) → Bool) → Bool)
    (suffix : (m : ℕ) → Fin (padding m) → Bool)
    (hvalue : ∀ m, start ≤ m → ∀ u,
      oracle m (Fin.append u (suffix m)) = value (m / scale) u)
    (easy : SmallOften (fun m => width (m / scale) + padding m) oracle) :
    SmallOften width value := by
  intro r rpos cutoff
  obtain ⟨n, found, hsize⟩ := allTablesSmallOften_of_suffix scale scale_pos start
    (fun _ => 0) width padding (fun n _ => value n) oracle (fun m _ => suffix m)
    (fun m h _ u => hvalue m h u) easy r rpos cutoff
  exact ⟨n, found, hsize (fun i => i.elim0)⟩

end PEqualNP.DenseTableauDiagonal
