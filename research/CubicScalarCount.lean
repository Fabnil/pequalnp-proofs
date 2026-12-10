import Mathlib

namespace PEqualNP.Research.CubicScalarCount

def tick (work : ℕ) (extra : Bool) : ℕ :=
  work + if work % 2 = 1 ∨ extra = true then 1 else 0

theorem tick_pair (w : ℕ) (b : Bool) :
    tick (tick (2 * w) b) b = 2 * (w + b.toNat) := by
  cases b
  · simp [tick]
  · simp [tick]
    omega

def doubled (bits : List Bool) : List Bool :=
  bits.flatMap (fun b => [b, b])

theorem doubled_count (bits : List Bool) (w : ℕ) :
    (doubled bits).foldl tick (2 * w) = 2 * (w + bits.count true) := by
  induction bits generalizing w with
  | nil => simp [doubled]
  | cons b bs ih =>
      simp only [doubled, List.flatMap_cons, List.foldl_append, List.foldl_cons,
        List.foldl_nil]
      rw [tick_pair]
      change (doubled bs).foldl tick (2 * (w + b.toNat)) = _
      rw [ih]
      cases b <;> simp [Nat.add_comm, Nat.add_left_comm]

theorem delayed_doubled_count (bits : List Bool) (w : ℕ) :
    (false :: (doubled bits ++ [false])).foldl tick (2 * w) =
      2 * (w + bits.count true) := by
  have idle (u : ℕ) : tick (2 * u) false = 2 * u := by
    simp [tick]
  simp only [List.foldl_cons, List.foldl_append, List.foldl_nil, idle, doubled_count]

theorem delayed_doubled_tail_one (bits : List Bool) (w : ℕ) :
    (false :: (doubled bits ++ [true])).foldl tick (2 * w) =
      2 * (w + bits.count true) + 1 := by
  have idle (u : ℕ) : tick (2 * u) false = 2 * u := by
    simp [tick]
  have one (u : ℕ) : tick (2 * u) true = 2 * u + 1 := by
    simp [tick]
  simp only [List.foldl_cons, List.foldl_append, List.foldl_nil, idle, doubled_count, one]

theorem complementary_threshold (total count offset : ℕ) (h : count < total) :
    2 * offset + (2 * (total - count) - 1) ≤ 2 * total - 1 ↔ offset ≤ count := by
  omega

theorem or_tail_order (base half a t : ℕ) (ha : a ≤ 1) (ht : t < half) :
    base * a + t < base + half := by
  have h := Nat.mul_le_mul_left base ha
  simp only [Nat.mul_one] at h
  omega

#print axioms tick_pair
#print axioms doubled_count
#print axioms delayed_doubled_count
#print axioms delayed_doubled_tail_one
#print axioms complementary_threshold
#print axioms or_tail_order

end PEqualNP.Research.CubicScalarCount
