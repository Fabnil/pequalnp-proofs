import Mathlib

namespace PEqualNP.Research.CubicClockHistory

def writePair (width : ℕ) (new : Bool × Bool) (scratch : List Bool) : List Bool :=
  (new.1 :: new.2 :: scratch).take width

theorem shifted_sample (width : ℕ) (writes : List (Bool × Bool)) (old : List Bool)
    (i : ℕ) (inside : 2 * writes.length + i < width) :
    (writes.foldl (fun rails pair => writePair width pair rails) old)[2 * writes.length + i]? =
      old[i]? := by
  induction writes generalizing old i with
  | nil =>
      simp
  | cons new rest ih =>
      have next : 2 * rest.length + (i + 2) < width := by
        simp only [List.length_cons] at inside
        omega
      simp only [List.foldl_cons, List.length_cons]
      rw [show 2 * (rest.length + 1) + i = 2 * rest.length + (i + 2) by omega, ih _ _ next]
      rw [writePair, List.getElem?_take_of_lt (show i + 2 < width by omega)]
      rfl

theorem scratch_tail_discriminates (stride a b : ℕ) (ha : a < 4 * stride) :
    a / 4 < stride + b / 4 := by omega

theorem constant_xor_pairs_force_capacity (f : ℕ → ℕ) (pairs limit mask : ℕ)
    (ordered : Monotone f) (nonzero : mask ≠ 0)
    (difference : ∀ i < pairs, f (2 * i) ^^^ f (2 * i + 1) = mask)
    (bounded : ∀ i < 2 * pairs, f i ≤ limit) :
    2 * pairs ≤ limit + 1 := by
  let k := mask.log2
  have pivot (i : ℕ) (hi : i < pairs) :
      (f (2 * i)).testBit k = false ∧ (f (2 * i + 1)).testBit k = true := by
    have atTop : mask.testBit k = true := Nat.testBit_log2 nonzero
    have xd := congrArg (fun n : ℕ => n.testBit k) (difference i hi)
    rw [Nat.testBit_xor, atTop] at xd
    have high (j : ℕ) (hj : k < j) :
        (f (2 * i)).testBit j = (f (2 * i + 1)).testBit j := by
      have small : mask < 2 ^ j := (Nat.log2_lt nonzero).mp hj
      have above := congrArg (fun n : ℕ => n.testBit j) (difference i hi)
      rw [Nat.testBit_xor, Nat.testBit_eq_false_of_lt small] at above
      cases hl : (f (2 * i)).testBit j <;>
        cases hr : (f (2 * i + 1)).testBit j <;> simp_all
    cases hl : (f (2 * i)).testBit k <;>
      cases hr : (f (2 * i + 1)).testBit k
    · simp [hl, hr] at xd
    · exact ⟨rfl, rfl⟩
    · have wrong := Nat.lt_of_testBit k hr hl (fun j hj => (high j hj).symm)
      exact (not_lt_of_ge (ordered (by omega)) wrong).elim
    · simp [hl, hr] at xd
  have label (i : ℕ) (hi : i < 2 * pairs) :
      (f i).testBit k = decide (i % 2 = 1) := by
    have repr : 2 * (i / 2) + i % 2 = i := by omega
    have within : i / 2 < pairs := by omega
    have h := pivot (i / 2) within
    by_cases even : i % 2 = 0
    · have eq : i = 2 * (i / 2) := by omega
      rw [← eq] at h
      simpa [even] using h.1
    · have odd : i % 2 = 1 := by omega
      have eq : i = 2 * (i / 2) + 1 := by omega
      rw [← eq] at h
      simpa [odd] using h.2
  have strict (i : ℕ) (hi : i + 1 < 2 * pairs) : f i < f (i + 1) := by
    refine lt_of_le_of_ne (ordered (by omega)) ?_
    intro eq
    have flip : (i + 1) % 2 = 1 - i % 2 := by omega
    have u := label i (by omega)
    have v := label (i + 1) hi
    rw [← eq, flip, u] at v
    by_cases even : i % 2 = 0
    · simp [even] at v
    · simp [show i % 2 = 1 by omega] at v
  have grows (i : ℕ) (hi : i < 2 * pairs) : i ≤ f i := by
    induction i with
    | zero => omega
    | succ i ih =>
        have first := ih (by omega)
        have next := strict i hi
        omega
  by_cases empty : pairs = 0
  · simp [empty]
  · have fit : 2 * pairs - 1 < 2 * pairs := by omega
    have reach := grows (2 * pairs - 1) fit
    have cap := bounded (2 * pairs - 1) fit
    omega

#print axioms shifted_sample
#print axioms scratch_tail_discriminates
#print axioms constant_xor_pairs_force_capacity

end PEqualNP.Research.CubicClockHistory
