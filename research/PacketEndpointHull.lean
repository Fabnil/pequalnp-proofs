import Mathlib

namespace PEqualNP.Research.PacketEndpointHull

variable {α : Type*} [LinearOrder α] [OrderBot α] [OrderTop α]

def trajectory (letter : ℕ → α → α) (start : α) : ℕ → α
  | 0 => start
  | n + 1 => letter n (trajectory letter start n)

def endpointHull (letter : ℕ → α → α) (n : ℕ) (x : α) : Prop :=
  trajectory letter ⊥ n ≤ x ∧ x ≤ trajectory letter ⊤ n

theorem hull_initial (letter : ℕ → α → α) (x : α) : endpointHull letter 0 x :=
  ⟨bot_le, le_top⟩

theorem hull_step (letter : ℕ → α → α) (h : ∀ n, Monotone (letter n))
    (n : ℕ) {x : α} (hx : endpointHull letter n x) :
    endpointHull letter (n + 1) (letter n x) :=
  ⟨h n hx.1, h n hx.2⟩

theorem hull_terminal (letter : ℕ → α → α) (terminal : ℕ) (safe : α → Prop)
    (h : trajectory letter ⊥ terminal = trajectory letter ⊤ terminal)
    (hSafe : safe (trajectory letter ⊥ terminal))
    {x : α} (hx : endpointHull letter terminal x) : safe x := by
  have hx' : x = trajectory letter ⊥ terminal :=
    le_antisymm (hx.2.trans_eq h.symm) hx.1
  simpa [hx'] using hSafe

def ordinaryRight (q v : ℕ) : ℕ :=
  if 2 * q ≤ v then v - q else v / 2

def reflectedLeft (q v : ℕ) (carry : Bool) : ℕ :=
  if 2 * q ≤ v then 2 * (v - 2 * q) + carry.toNat else 0

theorem ordinary_right_decreases (q v : ℕ) : ordinaryRight q v ≤ v := by
  unfold ordinaryRight
  split <;> omega

theorem ordinary_right_upper (q v : ℕ) (hv : v < 4 * q) :
    ordinaryRight q v < 3 * q := by
  unfold ordinaryRight
  split <;> omega

theorem ordinary_right_twice_lower (q v : ℕ) (hv : v < 4 * q) :
    ordinaryRight q (ordinaryRight q v) < 2 * q := by
  have h := ordinary_right_upper q v hv
  generalize ordinaryRight q v = w at h ⊢
  unfold ordinaryRight
  split <;> omega

theorem reflected_left_decreases (q v : ℕ) (carry : Bool) (hv : v < 4 * q) :
    reflectedLeft q v carry ≤ v := by
  have hCarry : carry.toNat ≤ 1 := by cases carry <;> decide
  unfold reflectedLeft
  split <;> omega

theorem reflected_left_zero_on_lower (q v : ℕ) (carry : Bool) (hv : v < 2 * q) :
    reflectedLeft q v carry = 0 := by
  simp [reflectedLeft, Nat.not_le.mpr hv]

theorem reflected_left_after_right_lower (q v : ℕ) (carry : Bool) (hv : v < 4 * q) :
    reflectedLeft q (ordinaryRight q v) carry < 2 * q := by
  have h := ordinary_right_upper q v hv
  have hCarry : carry.toNat ≤ 1 := by cases carry <;> decide
  generalize ordinaryRight q v = w at h ⊢
  unfold reflectedLeft
  split <;> omega

end PEqualNP.Research.PacketEndpointHull

#print axioms PEqualNP.Research.PacketEndpointHull.hull_step
#print axioms PEqualNP.Research.PacketEndpointHull.hull_terminal
#print axioms PEqualNP.Research.PacketEndpointHull.ordinary_right_twice_lower
#print axioms PEqualNP.Research.PacketEndpointHull.reflected_left_after_right_lower
