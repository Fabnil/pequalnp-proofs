import Mathlib

namespace PEqualNP.Research.QuarticRankOnePrefix

/-- The altered left letter, with `half` the place value of the top bit. -/
def leftPrefix (half q x : Nat) : Nat :=
  if x < half then 2 * q
  else
    let y := x - half
    4 * (y / 2) + 2 * ((q + (y / 4) % 2) % 2)

private theorem quarter_eq (a b : Nat) (h : a / 2 = b / 2) : a / 4 = b / 4 := by
  calc
    a / 4 = a / 2 / 2 := by rw [Nat.div_div_eq_div_mul]
    _ = b / 2 / 2 := by rw [h]
    _ = b / 4 := by rw [Nat.div_div_eq_div_mul]

theorem leftPrefix_ordered (half q : Nat) (hq : q ≤ 1) : Monotone (leftPrefix half q) := by
  intro x y hxy
  by_cases hy : y < half
  · have hx : x < half := hxy.trans_lt hy
    simp [leftPrefix, hx, hy]
  · unfold leftPrefix
    rw [ite_eq_right hy]
    dsimp only
    by_cases hx : x < half
    · rw [ite_eq_left hx]
      by_cases hz : (y - half) / 2 = 0
      · have hquarter : (y - half) / 4 = 0 := quarter_eq _ 0 (by simpa using hz)
        rw [hz, hquarter]
        have hmod : q % 2 = q := Nat.mod_eq_of_lt (by omega)
        simp [hmod]
      · omega
    · rw [ite_eq_right hx]
      have hd : (x - half) / 2 ≤ (y - half) / 2 :=
        Nat.div_le_div_right (Nat.sub_le_sub_right hxy half)
      by_cases he : (x - half) / 2 = (y - half) / 2
      · rw [he, quarter_eq _ _ he]
      · omega

theorem leftUpperDelta (top bit : Bool) : ((top || bit) ^^ (top && bit)) = (top ^^ bit) := by
  cases top <;> cases bit <;> decide

theorem leftLowDelta (q top marker : Bool) :
    (q ^^ (marker || top)) ^^ (q ^^ (top && marker)) = (top ^^ marker) := by
  cases q <;> cases top <;> cases marker <;> decide

def run (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => run f n (f x)

theorem shrink (f : Nat → Nat) (k n x : Nat) (hf : ∀ t, 2 * f t ≤ t + 18)
    (hx : x ≤ 2 ^ (k + n) + 18) : run f n x ≤ 2 ^ k + 18 := by
  induction n generalizing x with
  | zero => simpa [run] using hx
  | succ n ih =>
    rw [run]
    refine ih (f x) ?_
    rw [show k + n.succ = k + n + 1 by omega, pow_succ] at hx
    have hfx := hf x
    omega

theorem phase01_below_half (f : Nat → Nat) (p x : Nat) (hp : 4 ≤ p)
    (hf : ∀ t, 2 * f t ≤ t + 18) (hx : x < 2 ^ (2 * p + 2)) :
    run f p x < 2 ^ (2 * p + 1) := by
  have hb : x ≤ 2 ^ (p + 2 + p) + 18 := by
    rw [show p + 2 + p = 2 * p + 2 by omega]
    omega
  have hrun := shrink f (p + 2) p x hf hb
  have hpow : (2 : Nat) ^ (p + 2) ≤ 2 ^ (2 * p) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hlarge : 18 < (2 : Nat) ^ (2 * p) :=
    (show 18 < (2 : Nat) ^ 8 by decide).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  rw [pow_succ]
  omega

private theorem run_eq_iterate (f : Nat → Nat) (p x : Nat) :
    run f p x = (f^[p]) x := by
  induction p generalizing x with
  | zero => rfl
  | succ p ih => rw [run, ih, Function.iterate_succ_apply]

theorem carry_right_copy_below_half (p : Nat) (carry right copy : Nat → Nat)
    (hp : 4 ≤ p) (hcarry : ∀ x, carry x ≤ x + 6)
    (hright : ∀ x, 2 * right x ≤ x + 12)
    (hcopy : ∀ x < 2 ^ (2 * p + 1), copy x < 2 ^ (2 * p + 1))
    (x : Nat) (hx : x < 2 ^ (2 * p + 2)) :
    copy (((right ∘ carry)^[p]) x) < 2 ^ (2 * p + 1) := by
  rw [← run_eq_iterate]
  apply hcopy
  refine phase01_below_half (right ∘ carry) p x hp (fun t => ?_) hx
  have hc := hcarry t
  have hr := hright (carry t)
  simp only [Function.comp_apply]
  omega

theorem packet_prefix_collapses (p q : Nat) (carry right copy : Nat → Nat)
    (hp : 4 ≤ p) (hcarry : ∀ x, carry x ≤ x + 6)
    (hright : ∀ x, 2 * right x ≤ x + 12)
    (hcopy : ∀ x < 2 ^ (2 * p + 1), copy x < 2 ^ (2 * p + 1))
    (x : Nat) (hx : x < 2 ^ (2 * p + 2)) :
    leftPrefix (2 ^ (2 * p + 1)) q (copy (((right ∘ carry)^[p]) x)) = 2 * q := by
  exact ite_eq_left (carry_right_copy_below_half p carry right copy hp hcarry hright hcopy x hx)

def firstValidation (v b : Bool) : Bool × Bool := (b && v, b && !v)

def prefixBits (n : Nat) (v b : Bool) : List Bool :=
  match n with
  | 0 => []
  | n + 1 => v :: prefixBits n (firstValidation v b).1 (firstValidation v b).2

theorem first_validation_flags (v b : Bool) :
    prefixBits 4 v b = [v, v && b, false, false] := by
  cases v <;> cases b <;> decide

#print axioms leftPrefix_ordered
#print axioms leftUpperDelta
#print axioms leftLowDelta
#print axioms phase01_below_half
#print axioms carry_right_copy_below_half
#print axioms packet_prefix_collapses
#print axioms first_validation_flags

end PEqualNP.Research.QuarticRankOnePrefix
