import Mathlib

namespace PEqualNP.Research.OppositeFlagScanner

def letter (g h z flag colour : Bool) : Fin 6 → Fin 6 :=
  if !g then ![0, 2, 2, 2, 2, 4]
  else if h then ![0, 0, 2, 2, 4, 4]
  else if flag then
    if colour then ![0, 4, 4, 4, 4, 4]
    else if z then ![0, 1, 1, 2, 4, 4] else ![0, 2, 3, 4, 4, 4]
  else
    if colour then ![0, 2, 2, 2, 4, 4] else ![0, 2, 2, 4, 4, 4]

theorem letter_ordered (g h z flag colour : Bool) : Monotone (letter g h z flag colour) := by
  cases g <;> cases h <;> cases z <;> cases flag <;> cases colour <;> decide +kernel

theorem off_flag_image (g h z colour : Bool) :
    Finset.univ.image (letter g h z false colour) = ({0, 2, 4} : Finset (Fin 6)) := by
  cases g <;> cases h <;> cases z <;> cases colour <;> decide +kernel

theorem on_flag_images (z : Bool) :
    Finset.univ.image (letter true false z true false) =
        insert (if z then 1 else 3) ({0, 2, 4} : Finset (Fin 6)) ∧
      Finset.univ.image (letter true false z true true) = ({0, 4} : Finset (Fin 6)) := by
  cases z <;> decide +kernel

#print axioms letter_ordered
#print axioms off_flag_image
#print axioms on_flag_images

end PEqualNP.Research.OppositeFlagScanner
