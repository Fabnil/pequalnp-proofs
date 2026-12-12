import Mathlib

namespace PEqualNP.Research.LongMediumExamples

def letter (sign scalar : Bool) (x : Fin 2048) : Fin 2048 :=
  let control := x.val / 1024
  let upper := if x.val.testBit 9 = sign then 512 * control + x.val % 512
    else 512 * (!sign).toNat + 511 * control
  Fin.ofNat 2048 (2 * upper + scalar.toNat)

def word42 (t : Nat) : Bool :=
  t.testBit 3 ^^ t.testBit 4 ^^ (t.testBit 1 && t.testBit 2)

def word33 (t : Nat) : Bool := t.testBit 4 ^^ (t.testBit 2 && t.testBit 3)

def packet (word : Nat → Bool) (color : Bool) (x : Fin 2048) : Fin 2048 :=
  (List.range 32).foldl (fun state t ↦ letter (t.testBit 4) (word t ^^ color) state) x

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem image42 :
    Finset.univ.image (packet word42 false) = {1, 3, 771, 899} ∧
    Finset.univ.image (packet word42 true) = {0, 1020} := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem image33 :
    Finset.univ.image (packet word33 false) = {0, 1008, 2032} ∧
    Finset.univ.image (packet word33 true) = {1, 15, 911} := by
  decide +kernel

theorem fixed33 :
    packet word33 false 0 = 0 ∧ packet word33 false 1008 = 1008 ∧
    packet word33 false 2032 = 2032 ∧ packet word33 true 1 = 1 ∧
    packet word33 true 15 = 15 ∧ packet word33 true 911 = 911 := by
  decide +kernel

end PEqualNP.Research.LongMediumExamples

#print axioms PEqualNP.Research.LongMediumExamples.image42
#print axioms PEqualNP.Research.LongMediumExamples.image33
#print axioms PEqualNP.Research.LongMediumExamples.fixed33
