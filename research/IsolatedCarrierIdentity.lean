import Mathlib

namespace PEqualNP.Research.IsolatedCarrierIdentity

def letter (phase color : Bool) (slope : ℕ) (u : ℕ) (x : Fin 32) : Fin 32 :=
  let e := phase ^^ u.testBit 1
  let c := x.val.testBit 4
  let b := x.val.testBit 3
  let upper := if b = e then 8 * c.toNat + x.val % 8
    else 8 * (!e).toNat + 7 * c.toNat
  let clock := color ^^ (slope.testBit 0 && u.testBit 0) ^^
    (slope.testBit 1 && u.testBit 1) ^^ (slope.testBit 2 && u.testBit 2) ^^
    (slope.testBit 3 && u.testBit 3)
  let feedback := clock ^^ upper.testBit 3 ^^ upper.testBit 1 ^^ upper.testBit 0
  Fin.ofNat 32 (2 * upper + feedback.toNat)

def plateau (phase color : Bool) (slope : ℕ) (x : Fin 32) : Fin 32 :=
  (List.range 32).foldl (fun s u => letter phase color slope u s) x

def leftPlateau : Fin 32 → Fin 32 := plateau false false 13
def carrierPlateau : Fin 32 → Fin 32 := plateau true true 3
def rightPlateau : Fin 32 → Fin 32 := plateau false false 4
def beforeImage : Fin 3 → Fin 32 := ![1,12,24]
def afterImage : Fin 3 → Fin 32 := ![1,15,27]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
theorem plateau_images :
    Finset.univ.image leftPlateau = {1,12,24} ∧
      Finset.univ.image carrierPlateau = {1,12,19,30} ∧
      Finset.univ.image rightPlateau = {1,15,27} := by
  decide +kernel

theorem restored_ordinals (i : Fin 3) :
    rightPlateau (carrierPlateau (beforeImage i)) = afterImage i := by
  revert i
  decide +kernel

end PEqualNP.Research.IsolatedCarrierIdentity

#print axioms PEqualNP.Research.IsolatedCarrierIdentity.plateau_images
#print axioms PEqualNP.Research.IsolatedCarrierIdentity.restored_ordinals
