import Mathlib

namespace PEqualNP.Research.WidthThirtyTwoRankFour

def letter (sign color : Bool) (x : Fin 32) : Fin 32 :=
  let c := x.val.testBit 4
  let b := x.val.testBit 3
  let c' := if b = sign then c else !sign
  let low := if b = sign then 2 * (x.val % 8) else 14 * c.toNat
  Fin.ofNat 32 (16 * c'.toNat + low + ((!sign ^^ color) ^^ c').toNat)

def packet (color : Bool) (x : Fin 32) : Fin 32 :=
  letter true color (letter true color
    (letter false color (letter false color
      (letter true color (letter true color (letter false color (letter false color x)))))))

def fixedImage (color : Bool) : Finset (Fin 32) :=
  if color then {1, 3, 15, 28} else {0, 12, 19, 27}

theorem letter_monotone (sign color : Bool) : Monotone (letter sign color) := by
  cases sign <;> cases color <;> decide

set_option maxRecDepth 4000 in
theorem packet_image (color : Bool) : Finset.univ.image (packet color) = fixedImage color := by
  cases color <;> decide

theorem packet_rank_four (color : Bool) : (Finset.univ.image (packet color)).card = 4 := by
  rw [packet_image]
  cases color <;> decide

set_option maxRecDepth 4000 in
theorem packet_idempotent (color : Bool) : ∀ x, packet color (packet color x) = packet color x := by
  intro x
  cases color <;> fin_cases x <;> decide

end PEqualNP.Research.WidthThirtyTwoRankFour

#print axioms PEqualNP.Research.WidthThirtyTwoRankFour.letter_monotone
#print axioms PEqualNP.Research.WidthThirtyTwoRankFour.packet_image
#print axioms PEqualNP.Research.WidthThirtyTwoRankFour.packet_rank_four
#print axioms PEqualNP.Research.WidthThirtyTwoRankFour.packet_idempotent
