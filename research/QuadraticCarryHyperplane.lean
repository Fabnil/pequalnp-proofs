import Mathlib

namespace PEqualNP.Research.QuadraticCarryHyperplane

abbrev F := ZMod 2

variable {V : Type*} [AddCommGroup V] [Module F V]

theorem vanishes_on_kernel (d b : V →ₗ[F] F) (v : V) (unit : d v = 1)
    (zero : ∀ x, d x = 0 → b x = 0) :
    b = (b v) • d := by
  ext x
  have onker : d (x - (d x) • v) = 0 := by
    simp [smul_eq_mul, unit]
  have relation : b x - d x * b v = 0 := by
    simpa [smul_eq_mul] using zero _ onker
  change b x = b v * d x
  rw [mul_comm]
  exact sub_eq_zero.mp relation

theorem affine_agreement_on_hyperplane (d a b : V →ₗ[F] F) (v : V) (unit : d v = 1)
    (p c e : F) (agree : ∀ x, d x = p → a x + c = b x + e) :
    ∃ coeff : F, a - b = coeff • d ∧ c - e = -(coeff * p) := by
  let x₀ := p • v
  have base : d x₀ = p := by simp [x₀, smul_eq_mul, unit]
  have base_eq := agree x₀ base
  have onker : ∀ w, d w = 0 → (a - b) w = 0 := by
    intro w hw
    have shifted : d (x₀ + w) = p := by simp [base, hw]
    have shifted_eq := agree _ shifted
    simp only [map_add] at shifted_eq
    change a w - b w = 0
    linear_combination shifted_eq - base_eq
  let coeff := (a - b) v
  have scale : a - b = coeff • d := vanishes_on_kernel d (a - b) v unit onker
  refine ⟨coeff, scale, ?_⟩
  have value : (a - b) x₀ = coeff * p := by rw [scale]; simp [smul_eq_mul, base]
  change a x₀ - b x₀ = coeff * p at value
  linear_combination base_eq - value

theorem polar_decompose (d : V →ₗ[F] F) (polar : V →ₗ[F] V →ₗ[F] F)
    (v : V) (unit : d v = 1)
    (symmetric : ∀ x y, polar x y = polar y x)
    (diagonal : polar v v = 0)
    (zero : ∀ x y, d x = 0 → d y = 0 → polar x y = 0)
    (x y : V) :
    polar x y = d x * polar v y + d y * polar v x := by
  have first : d (x - (d x) • v) = 0 := by simp [smul_eq_mul, unit]
  have second : d (y - (d y) • v) = 0 := by simp [smul_eq_mul, unit]
  have relation := zero _ _ first second
  simp [map_sub, map_smul, smul_eq_mul, diagonal, symmetric x v] at relation
  linear_combination relation

end PEqualNP.Research.QuadraticCarryHyperplane

#print axioms PEqualNP.Research.QuadraticCarryHyperplane.vanishes_on_kernel
#print axioms PEqualNP.Research.QuadraticCarryHyperplane.affine_agreement_on_hyperplane
#print axioms PEqualNP.Research.QuadraticCarryHyperplane.polar_decompose
