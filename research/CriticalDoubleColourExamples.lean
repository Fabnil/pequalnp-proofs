import Mathlib

namespace PEqualNP.Research.CriticalDoubleColourExamples

def letter (sign colour tap : Bool) (state : Fin 64) : Fin 64 :=
  let control := state.val / 32
  let upper :=
    if state.val.testBit 4 = sign then
      16 * control + state.val % 16
    else
      16 * (!sign).toNat + 15 * control
  let feedback := colour ^^ (tap && upper.testBit 2)
  Fin.ofNat 64 (2 * upper + feedback.toNat)

def packet (colour tap : Bool) (state : Fin 64) : Fin 64 :=
  (List.range 16).foldl
    (fun state t => letter (t.testBit 2 ^^ t.testBit 3) colour tap state) state

theorem both_colour_images :
    Finset.univ.image (packet false true) = {0, 32, 63} ∧
    Finset.univ.image (packet true true) = {28, 33, 46} := by
  decide +kernel

theorem both_colour_images_fixed :
    packet false true 0 = 0 ∧ packet false true 32 = 32 ∧ packet false true 63 = 63 ∧
    packet true true 28 = 28 ∧ packet true true 33 = 33 ∧ packet true true 46 = 46 := by
  decide +kernel

theorem survival_exception :
    packet true false 0 = 31 ∧
    packet true false 1 = 47 ∧
    packet true false 48 = 63 := by
  decide +kernel

#print axioms both_colour_images
#print axioms both_colour_images_fixed
#print axioms survival_exception

end PEqualNP.Research.CriticalDoubleColourExamples
