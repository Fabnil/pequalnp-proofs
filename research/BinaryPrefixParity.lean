import Mathlib

namespace BinaryPrefixParity

def prefixParity (f : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | n + 1 => Bool.xor (prefixParity f n) (f n)

def paired (f : ℕ → Bool) (k : ℕ) : Bool := Bool.xor (f (2 * k)) (f (2 * k + 1))

theorem prefixParity_even (f : ℕ → Bool) (k : ℕ) :
    prefixParity f (2 * k) = prefixParity (paired f) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have count : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [count]
    simp only [prefixParity, ih, paired, Bool.xor_assoc]

theorem prefixParity_odd (f : ℕ → Bool) (k : ℕ) :
    prefixParity f (2 * k + 1) = Bool.xor (prefixParity (paired f) k) (f (2 * k)) := by
  rw [prefixParity, prefixParity_even]

theorem prefixParity_false (k : ℕ) : prefixParity (fun _ => false) k = false := by
  induction k with
  | zero => rfl
  | succ k ih => simp [prefixParity, ih]

/-- The support bits are ordered from least to most significant. -/
def monomial : List Bool → ℕ → Bool
  | [], _ => true
  | marked :: support, x =>
    (if marked then decide (x % 2 = 1) else true) && monomial support (x / 2)

/-- Delete the marked low positions, then multiply the first missing bit by
the remainder of the original monomial. -/
def antidifference : List Bool → ℕ → Bool
  | [], t => decide (t % 2 = 1)
  | false :: support, t => decide (t % 2 = 1) && monomial support (t / 2)
  | true :: support, t => antidifference support (t / 2)

theorem monomial_even (marked : Bool) (support : List Bool) (k : ℕ) :
    monomial (marked :: support) (2 * k) = (!marked && monomial support k) := by
  have div : (2 * k) / 2 = k := by omega
  have bit : (2 * k) % 2 = 0 := by omega
  cases marked <;> simp [monomial, bit, div]

theorem monomial_odd (marked : Bool) (support : List Bool) (k : ℕ) :
    monomial (marked :: support) (2 * k + 1) = monomial support k := by
  have div : (2 * k + 1) / 2 = k := by omega
  have bit : (2 * k + 1) % 2 = 1 := by omega
  cases marked <;> simp [monomial, bit, div]

theorem paired_monomial_false (support : List Bool) :
    paired (monomial (false :: support)) = fun _ => false := by
  funext k
  simp [paired, monomial_even, monomial_odd]

theorem paired_monomial_true (support : List Bool) :
    paired (monomial (true :: support)) = monomial support := by
  funext k
  simp [paired, monomial_even, monomial_odd]

theorem prefixParity_monomial (support : List Bool) (t : ℕ) :
    prefixParity (monomial support) t = antidifference support t := by
  induction support generalizing t with
  | nil =>
    change prefixParity (fun _ => true) t = decide (t % 2 = 1)
    have p : paired (fun _ => true) = fun _ => false := rfl
    have bit : t % 2 = 0 ∨ t % 2 = 1 := by omega
    rcases bit with even | odd
    · have tform : t = 2 * (t / 2) := by omega
      conv_lhs => rw [tform, prefixParity_even, p, prefixParity_false]
      simp [even]
    · have tform : t = 2 * (t / 2) + 1 := by omega
      conv_lhs => rw [tform, prefixParity_odd, p, prefixParity_false]
      simp [odd]
  | cons marked support ih =>
    have bit : t % 2 = 0 ∨ t % 2 = 1 := by omega
    rcases bit with even | odd <;> cases marked
    · have tform : t = 2 * (t / 2) := by omega
      conv_lhs => rw [tform, prefixParity_even, paired_monomial_false, prefixParity_false]
      simp [antidifference, even]
    · have tform : t = 2 * (t / 2) := by omega
      conv_lhs => rw [tform, prefixParity_even, paired_monomial_true, ih]
      rfl
    · have tform : t = 2 * (t / 2) + 1 := by omega
      conv_lhs => rw [tform, prefixParity_odd, paired_monomial_false, prefixParity_false, monomial_even]
      simp [antidifference, odd]
    · have tform : t = 2 * (t / 2) + 1 := by omega
      conv_lhs => rw [tform, prefixParity_odd, paired_monomial_true, ih, monomial_even]
      simp [antidifference]

end BinaryPrefixParity
