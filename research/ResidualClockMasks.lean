import Mathlib

namespace PEqualNP.Research.ResidualClockMasks

def upper (mode : Bool) (x : Fin 4) : Bool :=
  if mode then x.val != 0 else x.val == 3

def projected (delta : Fin 3) (mode a : Bool) (x : Fin 4) : Fin 4 :=
  let dif := delta.val + 1
  let pivot := if mode then dif else 3 - dif
  let singleton := if mode then x.val == 0 else x.val == 3
  let b := if singleton || x.val == pivot then a else decide (pivot < x.val)
  Fin.ofNat 4 (2 * (upper mode x).toNat + b.toNat)

def decoration (signature : Fin 16) (y : Fin 4) : Bool :=
  signature.val.testBit y.val

def affineDecoration (alpha beta offset : Bool) (y : Fin 4) : Bool :=
  ((alpha && y.val.testBit 1) ^^ (beta && y.val.testBit 0)) ^^ offset

def rawDecoration (delta : Fin 3) (mode : Bool) (signature : Fin 16) (x : Fin 8) : Bool :=
  decoration signature (projected delta mode (x.val.testBit 0) (Fin.ofNat 4 (x.val / 2)))

def cubic (f : Fin 8 → Bool) : Bool :=
  (((f 0 ^^ f 1) ^^ (f 2 ^^ f 3)) ^^ ((f 4 ^^ f 5) ^^ (f 6 ^^ f 7)))

def quadraticSignature (f : Fin 8 → Bool) : Bool × Bool × Bool :=
  ((f 0 ^^ f 1) ^^ (f 2 ^^ f 3),
    (f 0 ^^ f 1) ^^ (f 4 ^^ f 5), (f 0 ^^ f 2) ^^ (f 4 ^^ f 6))

theorem decoration_affine_of_noCubic : ∀ (delta : Fin 3) (mode : Bool) (signature : Fin 16),
    cubic (rawDecoration delta mode signature) = false →
      ∃ alpha beta offset : Bool, ∀ y, decoration signature y = affineDecoration alpha beta offset y := by
  decide +kernel

theorem fixed_decoration_slopes : ∀ (delta : Fin 3) (mode firstOtherMode : Bool)
    (alpha beta offset otherAlpha otherBeta otherOffset : Bool),
    quadraticSignature (fun x => affineDecoration alpha beta offset
      (projected delta mode (x.val.testBit 0) (Fin.ofNat 4 (x.val / 2)))) =
    quadraticSignature (fun x => affineDecoration otherAlpha otherBeta otherOffset
      (projected delta firstOtherMode (x.val.testBit 0) (Fin.ofNat 4 (x.val / 2)))) →
    alpha = otherAlpha ∧ beta = otherBeta := by
  decide +kernel

def effective (delta : Fin 3) (mode alpha beta offset : Bool) (x : Fin 4) : Fin 4 :=
  projected delta mode (affineDecoration alpha beta offset x) x

def rank (f : Fin 4 → Fin 4) : ℕ := (Finset.univ.image f).card

theorem forced_small_rank : ∀ (delta : Fin 3) (mode alpha beta : Bool), delta ≠ 1 →
    rank (effective delta mode alpha beta false) ≤ 2 ∨
      rank (effective delta mode alpha beta true) ≤ 2 := by
  decide +kernel

def bridgeTable (mode outer : Bool) (x : Fin 4) : Fin 4 :=
  effective 1 mode true false outer x

theorem bridge_rank : ∀ (oldMode oldOuter mode outer : Bool),
    rank (bridgeTable mode outer ∘ bridgeTable oldMode oldOuter) = 3 ↔
    if oldMode = mode then oldOuter = false ∧ outer = true
    else oldOuter = false ∨ outer = false := by
  decide +kernel

end PEqualNP.Research.ResidualClockMasks

#print axioms PEqualNP.Research.ResidualClockMasks.decoration_affine_of_noCubic
#print axioms PEqualNP.Research.ResidualClockMasks.fixed_decoration_slopes
#print axioms PEqualNP.Research.ResidualClockMasks.forced_small_rank
#print axioms PEqualNP.Research.ResidualClockMasks.bridge_rank
