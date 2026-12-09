import Std

namespace LowDegreeOrderedCut

def bit (x : Fin 8) (i : Nat) : Bool := x.val.testBit i

def enc (b a l : Bool) : Nat :=
  4 * b.toNat + 2 * a.toNat + l.toNat

/-- The bit z is the value of the cubic challenge polynomial. -/
def five (p q u v z : Bool) (x : Fin 8) : Nat :=
  let b := bit x 2
  let a := bit x 1
  let l := bit x 0
  let c := u && !v
  let d := p && q && !v
  let change := (!p && a && l) ^^ (!p && !q && l) ^^ (!p && q && a)
  let bp := b ^^ (d && !b && a)
  let ap := a ^^ (c && change) ^^ (d && a)
  let lp := (v && (l ^^ (z && (l ^^ q)))) ^^ (!v && (u ^^ q ^^ true))
  enc bp ap lp

theorem five_ordered :
    ∀ (p q u v z : Bool) (x y : Fin 8), x ≤ y → five p q u v z x ≤ five p q u v z y := by
  decide +kernel

theorem five_subphase :
    ∀ (q z : Bool) (x : Fin 8),
      five false q false false z x = enc (bit x 2) (bit x 1) (!q) ∧
      five false q false true z x = enc (bit x 2) (bit x 1) (if z then q else bit x 0) ∧
      five false q true false z x =
        enc (bit x 2) (if q then bit x 1 && bit x 0 else bit x 1 || bit x 0) q ∧
      five false q true true z x = enc (bit x 2) (bit x 1) (if z then q else bit x 0) := by
  decide +kernel

theorem five_absorbs :
    ∀ (q u v z : Bool) (x : Fin 8), (bit x 2 = true → 4 ≤ five true q u v z x) ∧
      five true true u false z x = enc (bit x 2 || bit x 1) false (u ^^ true ^^ true) := by
  decide +kernel

def four (q u v z : Bool) (x : Fin 4) : Nat :=
  let a := x.val.testBit 1
  let l := x.val.testBit 0
  let r := z ^^ true ^^ u ^^ v ^^ (q && v && !u)
  let s := a ^^ true ^^ u ^^ v
  let ap := a ^^ (u && !v && ((l && !a) ^^ (q && (a ^^ l))))
  let lp := l ^^ (r && (l ^^ s)) ^^ ((u ^^ v) && a && !l)
  enc false ap lp

theorem four_ordered :
    ∀ (q u v z : Bool) (x y : Fin 4), x ≤ y → four q u v z x ≤ four q u v z y := by
  decide +kernel

theorem four_commit :
    ∀ (q z : Bool) (x : Fin 4),
      (four q true false z x).testBit 1 =
        (if q then x.val.testBit 1 && x.val.testBit 0 else x.val.testBit 1 || x.val.testBit 0) := by
  decide +kernel

def encShared (b a v s : Bool) : Nat :=
  8 * b.toNat + 4 * a.toNat + 2 * v.toNat + s.toNat

/-- A challenge stored in the least significant bit is processed one letter later. -/
def sharedFour (p q u v z : Bool) (x : Fin 16) : Nat :=
  let b := x.val.testBit 3
  let a := x.val.testBit 2
  let value := x.val.testBit 1
  let scratch := x.val.testBit 0
  let bp := b ^^ (p && u && !b && a)
  let ap := a ^^ (u && ((!p && ((value && !a) ^^ (q && (a ^^ value)))) ^^ (p && a)))
  let vp := (!u && !v && !q) ^^
    (!u && v && ((value && scratch) ^^ (q && (value ^^ scratch)))) ^^ (u && q)
  encShared bp ap vp (z ^^ !q)

theorem sharedFour_ordered :
    ∀ (p q u v z : Bool) (x y : Fin 16), x ≤ y →
      sharedFour p q u v z x ≤ sharedFour p q u v z y := by
  decide +kernel

theorem sharedFour_subphase :
    ∀ (p q v z : Bool) (x : Fin 16),
      sharedFour p q false v z x =
        encShared (x.val.testBit 3) (x.val.testBit 2)
          (if v then
            if q then x.val.testBit 1 || x.val.testBit 0
            else x.val.testBit 1 && x.val.testBit 0
          else !q) (z ^^ !q) ∧
      sharedFour p q true v z x =
        encShared (if p then x.val.testBit 3 || x.val.testBit 2 else x.val.testBit 3)
          (if p then false else
            if q then x.val.testBit 2 && x.val.testBit 1
            else x.val.testBit 2 || x.val.testBit 1) q (z ^^ !q) := by
  decide +kernel

end LowDegreeOrderedCut

#print axioms LowDegreeOrderedCut.five_ordered
#print axioms LowDegreeOrderedCut.five_subphase
#print axioms LowDegreeOrderedCut.five_absorbs
#print axioms LowDegreeOrderedCut.four_ordered
#print axioms LowDegreeOrderedCut.four_commit
#print axioms LowDegreeOrderedCut.sharedFour_ordered
#print axioms LowDegreeOrderedCut.sharedFour_subphase
