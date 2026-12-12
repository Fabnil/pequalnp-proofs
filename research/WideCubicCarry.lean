import Mathlib

namespace PEqualNP.Research.WideCubicCarry

def nae (a b c : Bool) : Bool := (a || b || c) && !(a && b && c)

theorem nae_polynomial (R : Type) [Ring R] (a b c : Bool) :
    (↑(nae a b c).toNat : R) =
      (↑a.toNat : R) + ↑b.toNat + ↑c.toNat - ↑a.toNat * ↑b.toNat -
        ↑b.toNat * ↑c.toNat - ↑c.toNat * ↑a.toNat := by
  cases a <;> cases b <;> cases c <;> simp [nae]

theorem or3_by_nae (a b c : Bool) :
    (a || b || c) = true ↔ ∃ q : Bool, nae a b q = true ∧ nae (!q) c false = true := by
  cases a <;> cases b <;> cases c <;> decide

theorem and_certificate (a b y : Bool) :
    y = (a && b) ↔
      ∃ q : Bool, (!y || a) = true ∧ (!y || b) = true ∧
        nae y (!a) q = true ∧ nae (!q) (!b) false = true := by
  cases a <;> cases b <;> cases y <;> decide

def carry (a b : Bool) : Bool := a && b

def tail (half : ℕ) (a b : Bool) (t : ℕ) : ℕ :=
  half * (a ^^ b).toNat + if b then 0 else t/2

def potential (half v : ℕ) (b : Bool) (t : ℕ) : ℕ :=
  2*half*(v+b.toNat) + if b then 0 else t

theorem local_potential_divides (half v t : ℕ) (a b : Bool) :
    potential half v (carry a b) (tail half a b t) =
      potential half (2*v+a.toNat) b t / 2 := by
  cases a <;> cases b <;> simp [potential, carry, tail] <;> ring_nf <;> omega

def wordDigit (v : ℕ) : Bool := decide (v % 2 = 1)

theorem recover_word_digit (v : ℕ) : 2*(v/2)+(wordDigit v).toNat = v := by
  by_cases h : v % 2 = 1
  · simp [wordDigit, h]
    omega
  · simp [wordDigit, h]
    omega

structure Frame where
  word : ℕ
  pending : Bool
  tailBits : ℕ

def Frame.step (half : ℕ) (s : Frame) : Frame :=
  ⟨s.word/2, carry (wordDigit s.word) s.pending,
    tail half (wordDigit s.word) s.pending s.tailBits⟩

def Frame.value (half : ℕ) (s : Frame) : ℕ := potential half s.word s.pending s.tailBits

theorem Frame.step_value (half : ℕ) (s : Frame) :
    (s.step half).value half = s.value half / 2 := by
  unfold Frame.step Frame.value
  rw [local_potential_divides, recover_word_digit]

def Frame.sweep (half : ℕ) : ℕ → Frame → Frame
  | 0, s => s
  | n+1, s => ((s.sweep half n).step half)

theorem Frame.sweep_word (half n : ℕ) (s : Frame) :
    (s.sweep half n).word = s.word / 2^n := by
  induction n with
  | zero => simp [Frame.sweep]
  | succ n ih =>
    change (s.sweep half n).word/2 = _
    rw [ih, Nat.div_div_eq_div_mul, pow_succ]

theorem Frame.sweep_value (half n : ℕ) (s : Frame) :
    (s.sweep half n).value half = s.value half / 2^n := by
  induction n with
  | zero => simp [Frame.sweep]
  | succ n ih => rw [Frame.sweep, Frame.step_value, ih, Nat.div_div_eq_div_mul, pow_succ]

theorem division_frame (v scale digit : ℕ) (hs : 0 < scale)
    (lo : digit*scale ≤ v) (hi : v < (digit+1)*scale) : v/scale = digit := by
  apply le_antisymm
  · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hs).2 hi)
  · exact (Nat.le_div_iff_mul_le hs).2 lo

/-- The data sweep clears the carry, reads the updated work in its tail and
puts the most significant residue `2` in the upper word for the last slot. -/
theorem prebridge_exact (half k w t : ℕ) (delta : Bool)
    (hm : 2*half = 2^k) (ht : t < 2*half) (fit : w+delta.toNat < 2*half) :
    let start : Frame := ⟨4*half+w, delta, t⟩
    let finish := start.sweep half k
    finish.word = 2 ∧ finish.pending = false ∧ finish.tailBits = w+delta.toNat := by
  let m := 2*half
  have hpos : 0 < m := by dsimp [m]; rw [hm]; positivity
  let start : Frame := ⟨2*m+w, delta, t⟩
  let finish := start.sweep half k
  have hWord : finish.word = 2 := by
    rw [Frame.sweep_word, ← hm]
    exact division_frame _ _ _ hpos (by dsimp [start, m]; omega) (by dsimp [start, m]; omega)
  have hVal : finish.value half = 2*m+w+delta.toNat := by
    rw [Frame.sweep_value, ← hm]
    change (m*(2*m+w+delta.toNat) + (if delta then 0 else t))/m = _
    have ht' : (if delta then 0 else t) < m := by split <;> assumption
    exact division_frame _ _ _ hpos
      (by rw [Nat.mul_comm (2*m+w+delta.toNat)]; omega)
      (by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (2*m+w+delta.toNat)]; omega)
  have hCarry : finish.pending = false := by
    cases h : finish.pending with
    | false => rfl
    | true =>
      simp [Frame.value, potential, hWord, h] at hVal
      dsimp [m] at hVal
      omega
  have hTail : finish.tailBits = w+delta.toNat := by
    simp [Frame.value, potential, hWord, hCarry, m] at hVal
    omega
  have hBase : 2*m+w = 4*half+w := by dsimp [m]; omega
  simpa only [start, finish, hBase] using And.intro hWord (And.intro hCarry hTail)

theorem last_bridge (half u : ℕ) (delta : Bool) :
    let f : Frame := ⟨2, false, 2*u+1+delta.toNat⟩
    let g := f.step half
    g.word = 1 ∧ g.pending = false ∧ g.tailBits = u+delta.toNat := by
  cases delta <;> simp [Frame.step, wordDigit, carry, tail] <;> omega

def localWork (half : ℕ) (a b : Bool) (t : ℕ) : ℕ :=
  2*half*(carry a b).toNat + tail half a b t

def markedWork (half : ℕ) (a b : Bool) (t : ℕ) : ℕ :=
  2*localWork half a b t + (!b).toNat

theorem marker_separates (half : ℕ) (a b c d : Bool) (s t : ℕ)
    (hs : s < 2*half) (ht : t < 2*half)
    (ordered : 2*a.toNat+b.toNat < 2*c.toNat+d.toNat) :
    markedWork half a b s < markedWork half c d t := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [markedWork, localWork, carry, tail] at * <;> omega

theorem active_fibre (half s t : ℕ) (a : Bool)
    (same : localWork half a false s = localWork half a false t) : s/2 = t/2 := by
  cases a <;> simp [localWork, carry, tail] at same <;> omega

end PEqualNP.Research.WideCubicCarry

#print axioms PEqualNP.Research.WideCubicCarry.nae_polynomial
#print axioms PEqualNP.Research.WideCubicCarry.and_certificate
#print axioms PEqualNP.Research.WideCubicCarry.local_potential_divides
#print axioms PEqualNP.Research.WideCubicCarry.Frame.sweep_word
#print axioms PEqualNP.Research.WideCubicCarry.Frame.sweep_value
#print axioms PEqualNP.Research.WideCubicCarry.prebridge_exact
#print axioms PEqualNP.Research.WideCubicCarry.last_bridge
#print axioms PEqualNP.Research.WideCubicCarry.marker_separates
#print axioms PEqualNP.Research.WideCubicCarry.active_fibre
