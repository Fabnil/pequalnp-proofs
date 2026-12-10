import Mathlib

namespace PEqualNP.Research.AlternatingQuadratic

def pack (a u v w : Bool) : ℕ :=
  8 * a.toNat + 4 * u.toNat + 2 * v.toNat + w.toNat

def step (b : Bool) (x : ℕ) : ℕ :=
  8 * b.toNat + min (x - 4) 7

def dead : Finset ℕ :=
  {0, 1, 3, 4, 7, 8, 11, 12, 13, 15}

theorem step_mono (b : Bool) : Monotone (step b) := by
  intro x y h
  unfold step
  exact Nat.add_le_add_left (min_le_min (Nat.sub_le_sub_right h 4) le_rfl) _

theorem step_bits (b a u v w : Bool) :
    step b (pack a u v w) =
      pack b a ((a && u) ^^ ((a ^^ u) && v)) ((a && u) ^^ ((a ^^ u) && w)) := by
  cases b <;> cases a <;> cases u <;> cases v <;> cases w <;> decide

theorem live_moves :
    step true 5 = 9 ∧ step false 9 = 5 ∧ step false 5 = 1 ∧ step true 9 = 13 := by
  decide

theorem dead_closed (b : Bool) (x : Fin 16) :
    x.val ∈ dead → step b x.val ∈ dead := by
  cases b <;> fin_cases x <;> decide

end PEqualNP.Research.AlternatingQuadratic

#print axioms PEqualNP.Research.AlternatingQuadratic.step_mono
#print axioms PEqualNP.Research.AlternatingQuadratic.step_bits
#print axioms PEqualNP.Research.AlternatingQuadratic.live_moves
#print axioms PEqualNP.Research.AlternatingQuadratic.dead_closed
