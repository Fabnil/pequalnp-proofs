import Mathlib

namespace PEqualNP.Research.QuarticFullImage

open Finset

theorem overflow_at_top (h v b tail : Nat) (hv : v < 8 * h)
    (hb : b ≤ 1) (ht : tail < 16 * h) :
    16 * h * (16 * h - 1) ≤ 16 * h * (2 * v + b) + tail ↔ v + b = 8 * h := by
  constructor
  · intro hx
    by_contra he
    have hn : 2 * v + b + 1 ≤ 16 * h - 1 := by omega
    have hm := Nat.mul_le_mul_left (16 * h) hn
    rw [Nat.mul_add, Nat.mul_one] at hm
    omega
  · intro he
    rw [show 2 * v + b = 16 * h - 1 by omega]
    omega

def fill (half : Nat) : Nat → Nat
  | 0 => half
  | n + 1 => 2 * fill half n + half

theorem fill_add_half (half n : Nat) : fill half n + half = 2 ^ (n + 1) * half := by
  induction n with
  | zero => simp [fill, two_mul]
  | succ n ih =>
    change 2 * fill half n + half + half = 2 ^ (n + 1 + 1) * half
    rw [pow_succ]
    nlinarith only [ih]

theorem fill_before_saturation (p k : Nat) (hp : 1 ≤ p) (hk : k < p) :
    fill (2 ^ (p - 1)) k < 2 ^ (2 * p - 1) := by
  have hf := fill_add_half (2 ^ (p - 1)) k
  rw [← pow_add] at hf
  have hb : (2 : Nat) ^ (k + 1 + (p - 1)) ≤ 2 ^ (2 * p - 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hpos : 0 < (2 : Nat) ^ (p - 1) := by positivity
  omega

theorem fill_anchor (p : Nat) (hp : 1 ≤ p) :
    fill (2 ^ (p - 1)) p = 2 ^ (2 * p) - 2 ^ (p - 1) := by
  have hf := fill_add_half (2 ^ (p - 1)) p
  rw [← pow_add, show p + 1 + (p - 1) = 2 * p by omega] at hf
  omega

theorem shifted_register_fits (p bits k y raw : Nat) (hbits : p + 4 ≤ bits)
    (hk : k < p) (hy : y < 2 ^ (k + (bits - p - 1))) (hraw : raw ≤ 2 * y) :
    raw < 2 ^ (bits - 1) := by
  have hpow : (2 : Nat) ^ (k + (bits - p - 1) + 1) ≤ 2 ^ (bits - 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_succ] at hpow
  omega

/-- The numeric carry prefix when the lower carry bit is one. -/
def retainedCarry (c y : Nat) : Nat := c * (y / c - (y / (2 * c)) % 2)

theorem carry_clears_upper_pair (c k tail : Nat) (ht : tail < c) :
    retainedCarry c ((4*k+3)*c+tail) = (4*k+2)*c := by
  have hc : 0 < c := by omega
  have hq : ((4*k+3)*c+tail)/c = 4*k+3 := by
    rw [Nat.add_comm, Nat.mul_comm (4*k+3), Nat.add_mul_div_left _ _ hc,
      Nat.div_eq_of_lt ht, zero_add]
  unfold retainedCarry
  rw [Nat.mul_comm 2 c, ← Nat.div_div_eq_div_mul, hq]
  rw [show (4*k+3) - ((4*k+3)/2)%2 = 4*k+2 by omega, Nat.mul_comm]

theorem carry_clears_lower_pair (c tail : Nat) (ht : tail < c) :
    retainedCarry c (c+tail) = c := by
  have hc : 0 < c := by omega
  have hq : (c+tail)/c = 1 := by
    calc
      (c + tail) / c = (tail + c * 1) / c := by simp [Nat.add_comm]
      _ = 1 := by rw [Nat.add_mul_div_left _ _ hc, Nat.div_eq_of_lt ht, zero_add]
  unfold retainedCarry
  rw [Nat.mul_comm 2 c, ← Nat.div_div_eq_div_mul, hq]
  simp

theorem second_image_absorbs_overflow {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] (first second : α → β) (before after : β → β)
    (overflow : β) (i₀ : α)
    (hfirst : univ.image before = insert overflow (univ.image first))
    (hinside : ∀ i, after (first i) = second i)
    (hoverflow : after overflow = second i₀) :
    univ.image (after ∘ before) = univ.image second := by
  rw [← image_image, hfirst, image_insert, hoverflow, image_image]
  have he : after ∘ first = second := funext hinside
  rw [he, insert_eq_of_mem (mem_image_of_mem _ (mem_univ i₀))]

theorem rank_after_full_projection {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (encode : α ↪ β) (old : α → α)
    (start body : β → β) (himage : univ.image start = univ.map encode)
    (hbody : ∀ i, body (encode i) = encode (old i)) :
    (univ.image (body ∘ start)).card = (univ.image old).card := by
  have he : body ∘ encode = encode ∘ old := funext hbody
  rw [← image_image, himage, map_eq_image, image_image, he, ← image_image,
    ← map_eq_image, card_map]

#print axioms overflow_at_top
#print axioms fill_add_half
#print axioms fill_before_saturation
#print axioms fill_anchor
#print axioms shifted_register_fits
#print axioms carry_clears_upper_pair
#print axioms carry_clears_lower_pair
#print axioms second_image_absorbs_overflow
#print axioms rank_after_full_projection

end PEqualNP.Research.QuarticFullImage
