import Mathlib

namespace PEqualNP.Research.MixedStickyGuard

def derivative (slopeB slopeG offset B G : Bool) : Bool :=
  ((slopeB && B) ^^ (slopeG && G)) ^^ offset

def active (slopeB slopeG mode B G : Bool) : Bool :=
  derivative slopeB slopeG (!((slopeB ^^ slopeG) && !mode)) B G

theorem guardB (mode B G : Bool) :
    active true false mode B G = (B ^^ mode) := by
  cases mode <;> cases B <;> cases G <;> decide

theorem guardG (mode B G : Bool) :
    active false true mode B G = (G ^^ mode) := by
  cases mode <;> cases B <;> cases G <;> decide

theorem guardEquality (mode B G : Bool) :
    active true true mode B G = !(B ^^ G) := by
  cases mode <;> cases B <;> cases G <;> decide

theorem equalityResetStaysInactive (mode nextMode : Bool) :
    active true true nextMode mode (!mode) = false := by
  rw [guardEquality]
  cases mode <;> decide

theorem derivativeBConstant (slopeB slopeG offset mode G : Bool)
    (inactiveZero : derivative slopeB slopeG offset mode false = false)
    (inactiveOne : derivative slopeB slopeG offset mode true = false) :
    derivative slopeB slopeG offset (!mode) G = slopeB := by
  cases slopeB <;> cases slopeG <;> cases offset <;> cases mode <;> cases G <;>
    simp_all [derivative]

theorem derivativeGConstant (slopeB slopeG offset mode B : Bool)
    (inactiveZero : derivative slopeB slopeG offset false mode = false)
    (inactiveOne : derivative slopeB slopeG offset true mode = false) :
    derivative slopeB slopeG offset B (!mode) = slopeG := by
  cases slopeB <;> cases slopeG <;> cases offset <;> cases mode <;> cases B <;>
    simp_all [derivative]

theorem derivativeEqualityConstant (slopeB slopeG offset B : Bool)
    (inactiveZero : derivative slopeB slopeG offset false true = false)
    (inactiveOne : derivative slopeB slopeG offset true false = false) :
    derivative slopeB slopeG offset B B = slopeB := by
  cases slopeB <;> cases slopeG <;> cases offset <;> cases B <;>
    simp_all [derivative]

theorem constantTailOnExceptionalQuadrant {A Z : Type*} (base : A → Bool) (tail : Z → Bool)
    (exceptional : A) (activeOnAll : ∀ z, (base exceptional ^^ tail z) = true)
    (quadrant : A) (left right : Z) :
    (base quadrant ^^ tail left) = (base quadrant ^^ tail right) := by
  have force (z : Z) : tail z = !base exceptional := by
    have activeHere := activeOnAll z
    cases first : base exceptional <;> cases second : tail z <;>
      simp [first, second] at activeHere ⊢
  rw [force left, force right]

end PEqualNP.Research.MixedStickyGuard

#print axioms PEqualNP.Research.MixedStickyGuard.guardB
#print axioms PEqualNP.Research.MixedStickyGuard.guardG
#print axioms PEqualNP.Research.MixedStickyGuard.guardEquality
#print axioms PEqualNP.Research.MixedStickyGuard.equalityResetStaysInactive
#print axioms PEqualNP.Research.MixedStickyGuard.derivativeBConstant
#print axioms PEqualNP.Research.MixedStickyGuard.derivativeGConstant
#print axioms PEqualNP.Research.MixedStickyGuard.derivativeEqualityConstant
#print axioms PEqualNP.Research.MixedStickyGuard.constantTailOnExceptionalQuadrant
