import Mathlib

/-!
# Local order and inverse laws for the streamed binary comparator

`h` is half the payload width. The physical chain has `8 * h` states, and
the adjacent blocks `[0, 2h)`, `[2h, 4h)`, `[4h, 6h)`, `[6h, 8h)`
have high bits `00`, `01`, `10`, `11`, respectively. The middle two
blocks are live. `d` is the common padding bit.
-/

namespace StreamedCubicComparison

def forwardZero (h d x : Nat) : Nat :=
  if x < 2 * h then x
  else if x < 3 * h then 2 * h + 2 * (x - 2 * h) + d
  else if x < 4 * h then 4 * h + 2 * (x - 3 * h) + d
  else if x < 6 * h then 6 * h + (x - 4 * h) / 2
  else 7 * h + (x - 6 * h) / 2

def forwardOne (h d x : Nat) : Nat :=
  if x < 2 * h then x / 2
  else if x < 4 * h then h + (x - 2 * h) / 2
  else if x < 5 * h then 2 * h + 2 * (x - 4 * h) + d
  else if x < 6 * h then 4 * h + 2 * (x - 5 * h) + d
  else x

def backwardZero (h d x : Nat) : Nat :=
  if x < 2 * h then x
  else if x < 4 * h then 2 * h + (x - 2 * h) / 2
  else if x < 6 * h then 3 * h + (x - 4 * h) / 2
  else if x < 7 * h then 4 * h + 2 * (x - 6 * h) + d
  else 6 * h + 2 * (x - 7 * h) + d

def backwardOne (h d x : Nat) : Nat :=
  if x < h then 2 * x + d
  else if x < 2 * h then 2 * h + 2 * (x - h) + d
  else if x < 4 * h then 4 * h + (x - 2 * h) / 2
  else if x < 6 * h then 5 * h + (x - 4 * h) / 2
  else x

def transferUp (h x : Nat) : Nat :=
  if 2 * h ≤ x ∧ x < 6 * h then 6 * h else x

def transferDown (h x : Nat) : Nat :=
  if 2 * h ≤ x ∧ x < 6 * h then 2 * h - 1 else x

theorem forwardZero_monotone (h d : Nat) (hd : d ≤ 1) : Monotone (forwardZero h d) := by
  intro x y hxy
  unfold forwardZero
  (repeat' split) <;> omega

theorem forwardOne_monotone (h d : Nat) (hd : d ≤ 1) : Monotone (forwardOne h d) := by
  intro x y hxy
  unfold forwardOne
  (repeat' split) <;> omega

theorem backwardZero_monotone (h d : Nat) (hd : d ≤ 1) : Monotone (backwardZero h d) := by
  intro x y hxy
  unfold backwardZero
  (repeat' split) <;> omega

theorem backwardOne_monotone (h d : Nat) (hd : d ≤ 1) : Monotone (backwardOne h d) := by
  intro x y hxy
  unfold backwardOne
  (repeat' split) <;> omega

theorem transferUp_monotone (h : Nat) : Monotone (transferUp h) := by
  intro x y hxy
  unfold transferUp
  (repeat' split) <;> omega

theorem transferDown_monotone (h : Nat) : Monotone (transferDown h) := by
  intro x y hxy
  unfold transferDown
  (repeat' split) <;> omega

theorem forwardZero_lt (h d x : Nat) (hd : d ≤ 1) (hx : x < 8 * h) :
    forwardZero h d x < 8 * h := by
  unfold forwardZero
  (repeat' split) <;> omega

theorem forwardOne_lt (h d x : Nat) (hd : d ≤ 1) (hx : x < 8 * h) :
    forwardOne h d x < 8 * h := by
  unfold forwardOne
  (repeat' split) <;> omega

theorem backwardZero_lt (h d x : Nat) (hd : d ≤ 1) (hx : x < 8 * h) :
    backwardZero h d x < 8 * h := by
  unfold backwardZero
  (repeat' split) <;> omega

theorem backwardOne_lt (h d x : Nat) (hd : d ≤ 1) (hx : x < 8 * h) :
    backwardOne h d x < 8 * h := by
  unfold backwardOne
  (repeat' split) <;> omega

theorem transferUp_lt (h x : Nat) (hx : x < 8 * h) : transferUp h x < 8 * h := by
  unfold transferUp
  split <;> omega

theorem transferDown_lt (h x : Nat) (hx : x < 8 * h) : transferDown h x < 8 * h := by
  unfold transferDown
  split <;> omega

theorem backwardZero_forwardZero (h d x : Nat) (hd : d ≤ 1) (hx : x < 8 * h)
    (hpad : x % 2 = d) : backwardZero h d (forwardZero h d x) = x := by
  unfold forwardZero
  (repeat' split) <;> unfold backwardZero <;> (repeat' split) <;> omega

theorem backwardOne_forwardOne (h d x : Nat) (hd : d ≤ 1) (hx : x < 8 * h)
    (hpad : x % 2 = d) : backwardOne h d (forwardOne h d x) = x := by
  unfold forwardOne
  (repeat' split) <;> unfold backwardOne <;> (repeat' split) <;> omega

theorem forwardZero_keeps_closest_low (h d : Nat) (hh : 0 < h) :
    forwardZero h d (2 * h - 1) = 2 * h - 1 := by
  unfold forwardZero
  split <;> omega

theorem forwardOne_keeps_closest_high (h d : Nat) :
    forwardOne h d (6 * h) = 6 * h := by
  unfold forwardOne
  (repeat' split) <;> omega

theorem forwardZero_sends_zero_tail_neighbor_high (h d : Nat) (hh : 0 < h) :
    forwardZero h d (4 * h) = 6 * h := by
  unfold forwardZero
  (repeat' split) <;> omega

theorem forwardOne_sends_one_tail_neighbor_low (h d : Nat) (hh : 0 < h) :
    forwardOne h d (4 * h - 1) = 2 * h - 1 := by
  unfold forwardOne
  (repeat' split) <;> omega

#print axioms forwardZero_monotone
#print axioms forwardOne_monotone
#print axioms backwardZero_monotone
#print axioms backwardOne_monotone
#print axioms transferUp_monotone
#print axioms transferDown_monotone
#print axioms forwardZero_lt
#print axioms forwardOne_lt
#print axioms backwardZero_lt
#print axioms backwardOne_lt
#print axioms transferUp_lt
#print axioms transferDown_lt
#print axioms backwardZero_forwardZero
#print axioms backwardOne_forwardOne
#print axioms forwardZero_keeps_closest_low
#print axioms forwardOne_keeps_closest_high
#print axioms forwardZero_sends_zero_tail_neighbor_high
#print axioms forwardOne_sends_one_tail_neighbor_low

end StreamedCubicComparison
