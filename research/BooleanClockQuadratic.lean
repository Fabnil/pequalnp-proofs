import Mathlib

namespace PEqualNP.Research.BooleanClockQuadratic

def bit {K : Type*} [Zero K] [One K] (value : Bool) : K :=
  if value then 1 else 0

def clockFourthDifference {K : Type*} [Sub K] (f : Bool → Bool → Bool → Bool → K) : K :=
  let d1 b c d := f true b c d - f false b c d
  let d2 c d := d1 true c d - d1 false c d
  let d3 d := d2 true d - d2 false d
  d3 true - d3 false

def fourClockQuadratic {K : Type*} [Field K]
    (constant l₁ l₂ l₃ l₄ q₁₂ q₁₃ q₁₄ q₂₃ q₂₄ q₃₄ : K)
    (t₁ t₂ t₃ t₄ : Bool) : K :=
  let x₁ : K := bit t₁
  let x₂ : K := bit t₂
  let x₃ : K := bit t₃
  let x₄ : K := bit t₄
  constant + l₁ * x₁ + l₂ * x₂ + l₃ * x₃ + l₄ * x₄ +
    q₁₂ * x₁ * x₂ + q₁₃ * x₁ * x₃ + q₁₄ * x₁ * x₄ +
    q₂₃ * x₂ * x₃ + q₂₄ * x₂ * x₄ + q₃₄ * x₃ * x₄

set_option maxHeartbeats 1200000 in
/-- The quartic coefficient identity for a Boolean quadratic on a raw clock face. -/
theorem booleanQuadraticFourClockCoefficients {K : Type*} [Field K]
    (twoNonzero : (2 : K) ≠ 0)
    (constant l₁ l₂ l₃ l₄ q₁₂ q₁₃ q₁₄ q₂₃ q₂₄ q₃₄ : K)
    (binary : ∀ t₁ t₂ t₃ t₄,
      let value := fourClockQuadratic constant l₁ l₂ l₃ l₄ q₁₂ q₁₃ q₁₄ q₂₃ q₂₄ q₃₄ t₁ t₂ t₃ t₄
      value = 0 ∨ value = 1) :
    q₁₂ * q₃₄ + q₁₃ * q₂₄ + q₁₄ * q₂₃ = 0 := by
  let q := fourClockQuadratic constant l₁ l₂ l₃ l₄ q₁₂ q₁₃ q₁₄ q₂₃ q₂₄ q₃₄
  have idempotent (a b c d : Bool) : q a b c d ^ 2 - q a b c d = 0 := by
    have hb : q a b c d = 0 ∨ q a b c d = 1 := binary a b c d
    rcases hb with hz | ho
    · simp [hz]
    · simp [ho]
  have expanded : clockFourthDifference (fun a b c d => q a b c d ^ 2 - q a b c d) =
      2 * (q₁₂ * q₃₄ + q₁₃ * q₂₄ + q₁₄ * q₂₃) := by
    simp only [clockFourthDifference, q, fourClockQuadratic, bit, Bool.false_eq_true,
      ↓reduceIte, mul_one, mul_zero, add_zero]
    ring
  have productZero : 2 * (q₁₂ * q₃₄ + q₁₃ * q₂₄ + q₁₄ * q₂₃) = 0 := by
    rw [← expanded]
    simp [clockFourthDifference, idempotent]
  exact (mul_eq_zero.mp productZero).resolve_left twoNonzero

/-- One Boolean clock position advances the linear span of all reachable vectors. -/
theorem reachableSpanStep {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (stepFalse stepTrue : V →ₗ[K] V) (reachable : Set V) :
    Submodule.span K (stepFalse '' reachable ∪ stepTrue '' reachable) =
      (Submodule.span K reachable).map stepFalse ⊔ (Submodule.span K reachable).map stepTrue := by
  rw [Submodule.span_union, Submodule.map_span, Submodule.map_span]

/-- A final linear test vanishes on every word precisely when it vanishes on the span. -/
theorem reachableSpanAnnihilation {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (inspect : V →ₗ[K] K) (reachable : Set V) :
    (∀ point ∈ Submodule.span K reachable, inspect point = 0) ↔
      (∀ point ∈ reachable, inspect point = 0) := by
  constructor
  · intro onSpan point member
    exact onSpan point (Submodule.subset_span member)
  · intro onReachable point member
    have inclusion : Submodule.span K reachable ≤ inspect.ker :=
      Submodule.span_le.mpr (fun sample sampleMem => onReachable sample sampleMem)
    exact inclusion member

end PEqualNP.Research.BooleanClockQuadratic

#print axioms PEqualNP.Research.BooleanClockQuadratic.booleanQuadraticFourClockCoefficients
#print axioms PEqualNP.Research.BooleanClockQuadratic.reachableSpanStep
#print axioms PEqualNP.Research.BooleanClockQuadratic.reachableSpanAnnihilation
