import Mathlib

namespace AffineForcedQuartic

def rawFormula (g gy gxy h hu hv huv : Bool) : Bool :=
  (g || !gxy) && (g || h) && (g || !hu) &&
  (gy || hv) && (!gxy || huv) && (h || hv)

def valid (x y u v g h : Bool) : Bool :=
  rawFormula g (g ^^ y) (g ^^ (x ^^ y)) h
    (h ^^ u) (h ^^ v) (h ^^ (u ^^ v))

def forced (x y u v : Bool) : Bool :=
  !((x == y) && u && (y || !v))

/-- There is a lift of every promised phase, and all lifts have the
    same first root value. The second root is existential. -/
theorem lift_iff_forced :
    ∀ x y u v g : Bool, (∃ h : Bool, valid x y u v g h = true) ↔
      g = forced x y u v := by
  decide

def bit (b : Bool) : ZMod 2 := if b then 1 else 0

/-- The squarefree polynomial has a nonzero four-variable term. -/
theorem multilinear_expansion :
    ∀ x y u v : Bool,
      bit (forced x y u v) =
        1 + bit u + bit x * bit u + bit y * bit u + bit u * bit v +
          bit x * bit u * bit v + bit y * bit u * bit v +
            bit x * bit y * bit u * bit v := by
  decide

#print axioms AffineForcedQuartic.lift_iff_forced
#print axioms AffineForcedQuartic.multilinear_expansion

end AffineForcedQuartic
