import Std

namespace QuadraticCharacterSum

def character (bit : Bool) : Int :=
  if bit then -1 else 1

def pairPhase (x y a b : Bool) : Bool :=
  (x && y) ^^ (a && x) ^^ (b && y)

theorem pairSum (a b : Bool) :
    character (pairPhase false false a b) +
    character (pairPhase false true a b) +
    character (pairPhase true false a b) +
    character (pairPhase true true a b) =
      2 * character (a && b) := by
  cases a <;> cases b <;> decide

theorem radicalSum (a : Bool) :
    character (a && false) + character (a && true) =
      if a then 0 else 2 := by
  cases a <;> decide

theorem characterMul (a b : Bool) :
    character (a ^^ b) = character a * character b := by
  cases a <;> cases b <;> decide

end QuadraticCharacterSum

#print axioms QuadraticCharacterSum.pairSum
#print axioms QuadraticCharacterSum.radicalSum
#print axioms QuadraticCharacterSum.characterMul
