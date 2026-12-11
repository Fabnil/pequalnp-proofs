import Mathlib

namespace PEqualNP.Research.CubicTerminalRank

def shiftIn (x : ℕ) (bit : Bool) : ℕ := 2 * x + bit.toNat

def expand (x : ℕ) (rails : List Bool) : ℕ := rails.foldl shiftIn x

def leftSweep (ceiling x : ℕ) (rails : List Bool) : ℕ :=
  rails.foldl (fun old bit => min (shiftIn old bit) ceiling) (min x ceiling)

theorem shiftIn_min (ceiling x : ℕ) (bit : Bool) :
    min (shiftIn (min x ceiling) bit) ceiling = min (shiftIn x bit) ceiling := by
  rcases le_total x ceiling with h | h
  · simp [min_eq_left h]
  · have hi (y : ℕ) (hy : ceiling ≤ y) : ceiling ≤ shiftIn y bit := by
      simp only [shiftIn]
      omega
    rw [min_eq_right h, min_eq_right (hi _ le_rfl), min_eq_right (hi _ h)]

theorem leftSweep_eq (ceiling x : ℕ) (rails : List Bool) :
    leftSweep ceiling x rails = min (expand x rails) ceiling := by
  induction rails generalizing x with
  | nil => rfl
  | cons bit rails ih =>
    unfold leftSweep at *
    rw [List.foldl_cons, shiftIn_min]
    exact ih (shiftIn x bit)

theorem expand_eq (x : ℕ) (rails : List Bool) :
    expand x rails = 2 ^ rails.length * x + expand 0 rails := by
  induction rails generalizing x with
  | nil => simp [expand]
  | cons bit rails ih =>
    simp only [expand, List.foldl_cons, List.length_cons]
    change expand (shiftIn x bit) rails = _ + expand (shiftIn 0 bit) rails
    rw [ih (shiftIn x bit), ih (shiftIn 0 bit), shiftIn, shiftIn, pow_succ]
    ring

theorem expand_zero_lt (rails : List Bool) : expand 0 rails < 2 ^ rails.length := by
  induction rails with
  | nil => decide
  | cons bit rails ih =>
    change expand (shiftIn 0 bit) rails < 2 ^ (rails.length + 1)
    rw [expand_eq, pow_succ]
    cases bit <;> simp [shiftIn] <;> omega

/-- At a completed left sweep the high work bit is exactly the halfcode threshold. -/
theorem terminal_high_bit (m p x z : ℕ) (hm : 0 < m) (hz : z < p) :
    p*m ≤ min (p*x+z) (2*(p*m)-1) ↔ m ≤ x := by
  have hp : 0 < p := by omega
  have hpm : 0 < p*m := Nat.mul_pos hp hm
  constructor
  · intro h
    by_contra! hxm
    have hh := Nat.mul_le_mul_left p (show x+1 ≤ m by omega)
    simp only [Nat.mul_add, mul_one] at hh
    exact (not_le_of_gt (show p*x+z < p*m by omega)) (le_trans h (min_le_left _ _))
  · intro h
    exact le_min (le_trans (Nat.mul_le_mul_left p h) (Nat.le_add_right _ _)) (by omega)

theorem division_frame (V H n : ℕ) (hH : 0 < H)
    (lo : n*H ≤ V) (hi : V < (n+1)*H) : V / H = n := by
  apply Nat.le_antisymm
  · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hH).2 hi)
  · exact (Nat.le_div_iff_mul_le hH).2 lo

theorem positive_satellite_upper (M V : ℕ) (hM : 0 < M)
    (lo : M ≤ V) (hi : V < 2*M) : V/M = 1 ∧ (V/M)/2 = 0 := by
  have hv : V/M = 1 := division_frame V M 1 hM (by simpa using lo) hi
  simp [hv]

theorem negative_satellite_upper (H V : ℕ) (hH : 0 < H)
    (lo : 4*H ≤ V) (hi : V < 5*H) :
    V/H = 4 ∧ (V/H)/2 = 2 ∧ (V/H)/2/2 = 1 := by
  have hv : V/H = 4 := division_frame V H 4 hH lo hi
  simp [hv]

def carry (sign mode a b : Bool) : Bool :=
  if sign ^^ mode then a || b else a && b

def tail (half : ℕ) (sign mode a b : Bool) (old : ℕ) : ℕ :=
  half * (a ^^ b ^^ sign ^^ mode).toNat +
    if b == sign then old / 2 else if sign then half - 1 else 0

def rightLocal (half : ℕ) (sign mode a : Bool) (old : Bool × ℕ) : Bool × ℕ :=
  (carry sign mode a old.1, tail half sign mode a old.1 old.2)

/-- The last positive right slot produces fixed work once the carry was set. -/
theorem positive_late_one_then_zero (half : ℕ) (old : Bool × ℕ) :
    let penultimate := rightLocal half false true true old
    (rightLocal half false true false penultimate) = (true, 0) := by
  rcases old with ⟨b, t⟩
  cases b <;> simp [rightLocal, carry, tail]

theorem positive_late_one_then_two_zeros (half : ℕ) (old : Bool × ℕ) :
    let step := rightLocal half false true
    step false (step false (step true old)) = (true, 0) := by
  rcases old with ⟨b, t⟩
  cases b <;> simp [rightLocal, carry, tail]

/-- The penultimate negative satellite transition has erased the full work tail,
so the final raw right letter receives exactly the same work on every later orbit. -/
theorem negative_satellite_late_three (half : ℕ) (hp : 0 < half) (old : Bool × ℕ) :
    let antepenultimate := rightLocal half true true false old
    let penultimate := rightLocal half true true false antepenultimate
    penultimate = (false, half - 1) ∧
      rightLocal half true true true penultimate = (false, 2*half - 1) := by
  rcases old with ⟨b, t⟩
  cases b <;> simp [rightLocal, carry, tail] <;> omega

theorem borrow_scanned_digit (half : ℕ) (hp : 0 < half) (mode delta : Bool) (old : ℕ) :
    rightLocal half true mode mode (!delta, old) =
      (!delta, if delta then 2*half - 1 else old/2) := by
  cases mode <;> cases delta <;> simp [rightLocal, carry, tail] <;> omega

def borrowTail (half : ℕ) (delta : Bool) (t : ℕ) : List Bool → ℕ
  | [] => t
  | mode :: modes =>
      borrowTail half delta (rightLocal half true mode mode (!delta, t)).2 modes

theorem zero_borrow_tail (half : ℕ) (hp : 0 < half) (modes : List Bool) (t : ℕ) :
    borrowTail half false t modes = t / 2 ^ modes.length := by
  induction modes generalizing t with
  | nil => simp [borrowTail]
  | cons mode modes ih =>
    simp only [borrowTail, borrow_scanned_digit half hp, Bool.false_eq_true, ite_false,
      ih, List.length_cons, Nat.div_div_eq_div_mul]
    congr 1
    rw [pow_succ, mul_comm]

theorem pending_borrow_tail (half : ℕ) (hp : 0 < half) (mode : Bool) (modes : List Bool)
    (t : ℕ) : borrowTail half true t (mode :: modes) = 2*half - 1 := by
  have step (r : Bool) (old : ℕ) :
      (rightLocal half true r r (!true, old)).2 = 2*half - 1 := by
    exact congrArg Prod.snd (borrow_scanned_digit half hp r true old)
  induction modes generalizing t mode with
  | nil => simp only [borrowTail, step]
  | cons next modes ih =>
    rw [borrowTail, step]
    exact ih next (2*half - 1)

theorem borrow_bridge (half : ℕ) (hp : 0 < half) :
    rightLocal half true true true (true, 0) = (true, 0) ∧
      rightLocal half true true true (false, 2*half - 1) = (false, 2*half - 1) := by
  simp [rightLocal, carry, tail]
  omega

def cap (g h : Bool) : Bool := g || h

/-- The cap depends on the two highest raw bits and is a numerical threshold. -/
theorem cap_threshold (half r : ℕ) (hr : r < half) (g h : Bool) :
    cap g h = true ↔ half ≤ (2*g.toNat + h.toNat)*half + r := by
  cases g <;> cases h <;> simp [cap] <;> omega

theorem cap_image (h : Bool) :
    (Finset.univ.image fun g : Bool => cap g h) =
      if h then {true} else {false, true} := by
  cases h <;> decide

end PEqualNP.Research.CubicTerminalRank

#print axioms PEqualNP.Research.CubicTerminalRank.leftSweep_eq
#print axioms PEqualNP.Research.CubicTerminalRank.expand_eq
#print axioms PEqualNP.Research.CubicTerminalRank.expand_zero_lt
#print axioms PEqualNP.Research.CubicTerminalRank.terminal_high_bit
#print axioms PEqualNP.Research.CubicTerminalRank.positive_satellite_upper
#print axioms PEqualNP.Research.CubicTerminalRank.negative_satellite_upper
#print axioms PEqualNP.Research.CubicTerminalRank.positive_late_one_then_zero
#print axioms PEqualNP.Research.CubicTerminalRank.positive_late_one_then_two_zeros
#print axioms PEqualNP.Research.CubicTerminalRank.negative_satellite_late_three
#print axioms PEqualNP.Research.CubicTerminalRank.borrow_scanned_digit
#print axioms PEqualNP.Research.CubicTerminalRank.zero_borrow_tail
#print axioms PEqualNP.Research.CubicTerminalRank.pending_borrow_tail
#print axioms PEqualNP.Research.CubicTerminalRank.borrow_bridge
#print axioms PEqualNP.Research.CubicTerminalRank.cap_threshold
#print axioms PEqualNP.Research.CubicTerminalRank.cap_image
