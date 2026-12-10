import Mathlib

namespace PEqualNP.Research.AffineLowPersistentDoubles

def letter (second sign low high : Bool) (x : Fin 32) : Fin 32 :=
  let c := x.val.testBit 4
  let b := x.val.testBit 3
  let upper := if b = sign then 8 * c.toNat + x.val % 8
    else 8 * (!sign).toNat + 7 * c.toNat
  let feedback := true ^^ low ^^ (second && high) ^^ upper.testBit 0
    ^^ (second && upper.testBit 3) ^^ (second && upper.testBit 1)
  Fin.ofNat 32 (2 * upper + feedback.toNat)

def period (second e : Bool) : Fin 32 → Fin 32 :=
  letter second (!e) true true ∘ letter second (!e) false true ∘
    letter second e true false ∘ letter second e false false

def plateau (second e : Bool) : Fin 32 → Fin 32 :=
  period second e ∘ period second e

def commonImage (second : Bool) : Finset (Fin 32) :=
  if second then {1, 12, 19, 30} else {3, 12, 19, 28}

theorem letter_monotone (second sign low high : Bool) :
    Monotone (letter second sign low high) := by
  cases second <;> cases sign <;> cases low <;> cases high <;> decide +kernel

theorem stabilized (second e : Bool) (x : Fin 32) :
    period second e (plateau second e x) = plateau second e x := by
  cases second <;> cases e <;> revert x <;> decide +kernel

theorem commonImage_fixed (second e : Bool) (x : Fin 32) :
    x ∈ commonImage second → plateau second e x = x := by
  cases second <;> cases e <;> revert x <;> decide +kernel

set_option maxRecDepth 5000 in
theorem twoPhase_image (second e : Bool) :
    Finset.univ.image (plateau second (!e) ∘ plateau second e) = commonImage second := by
  cases second <;> cases e <;> decide +kernel

theorem commonImage_card (second : Bool) : (commonImage second).card = 4 := by
  cases second <;> decide

end PEqualNP.Research.AffineLowPersistentDoubles

#print axioms PEqualNP.Research.AffineLowPersistentDoubles.letter_monotone
#print axioms PEqualNP.Research.AffineLowPersistentDoubles.stabilized
#print axioms PEqualNP.Research.AffineLowPersistentDoubles.commonImage_fixed
#print axioms PEqualNP.Research.AffineLowPersistentDoubles.twoPhase_image
#print axioms PEqualNP.Research.AffineLowPersistentDoubles.commonImage_card
