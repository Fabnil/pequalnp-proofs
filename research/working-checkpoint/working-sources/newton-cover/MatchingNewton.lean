import NewtonFlow
import Mathlib.Algebra.MvPolynomial.Basic

namespace PEqualNP.ResolutionCover.NewtonFlow

open PEqualNP.ProofComplexity
open PerfectCover (Triple perfectCNF)
open scoped BigOperators

/-- The zero-one exponent indexed by the selected coordinates. -/
noncomputable def bitExponent {I : Type} [Finite I] (b : I → Bool) : I →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => if b i then 1 else 0)

@[simp] theorem bitExponent_apply {I : Type} [Finite I] (b : I → Bool) (i : I) :
    bitExponent b i = if b i then 1 else 0 := rfl

theorem bitExponent_injective {I : Type} [Finite I] :
    Function.Injective (bitExponent : (I → Bool) → I →₀ ℕ) := by
  intro b c same
  funext i
  have equal := congrArg (fun f : I →₀ ℕ => f i) same
  simp only [bitExponent_apply] at equal
  cases hb : b i <;> cases hc : c i <;> simp_all

@[simp] theorem exponent_bitExponent {I : Type} [Finite I] (b : I → Bool) :
    Circuit.exponent (bitExponent b) = Polytope.point b := by
  funext i
  cases h : b i <;> simp [Circuit.exponent,Polytope.point,h]

/-- The real polynomial with one monomial for each perfect matching on the board. -/
noncomputable def matchingPolynomial (B : Finset Triple) : MvPolynomial ↥B ℝ := by
  classical
  exact ∑ b ∈ Finset.univ.filter (fun b : ↥B → Bool => Satisfies b (perfectCNF B)),
    MvPolynomial.monomial (bitExponent b) 1

theorem mem_matchingPolynomial_support (B : Finset Triple) (p : ↥B →₀ ℕ) :
    p ∈ (matchingPolynomial B).support ↔ ∃ b, Satisfies b (perfectCNF B) ∧ bitExponent b = p := by
  classical
  rw [MvPolynomial.mem_support_iff,matchingPolynomial,MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  constructor
  · intro nonzero
    by_contra absent
    apply nonzero
    refine Finset.sum_eq_zero fun b hb => ?_
    have valid := (Finset.mem_filter.mp hb).2
    have neq : bitExponent b ≠ p := fun h => absent ⟨b,valid,h⟩
    simp [neq]
  · rintro ⟨b,valid,same⟩
    apply ne_of_gt
    refine Finset.sum_pos' (fun a _ => ?_) ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,valid⟩,?_⟩
    · split_ifs <;> norm_num
    · simp [same]

theorem bitExponent_mem_matchingPolynomial_support (B : Finset Triple) (b : ↥B → Bool) :
    bitExponent b ∈ (matchingPolynomial B).support ↔ Satisfies b (perfectCNF B) := by
  rw [mem_matchingPolynomial_support]
  constructor
  · rintro ⟨c,valid,same⟩
    exact bitExponent_injective same ▸ valid
  · exact fun valid => ⟨b,valid,rfl⟩

/-- The Newton polytope of the matching polynomial is the perfect-matching polytope. -/
theorem matchingPolynomial_newton (B : Finset Triple) :
    convexHull ℝ (Circuit.exponent '' (↑(matchingPolynomial B).support : Set (↥B →₀ ℕ))) =
      Polytope.matchingPolytope B := by
  unfold Polytope.matchingPolytope Polytope.satPolytope Polytope.satPoints
  apply congrArg (convexHull ℝ)
  ext x
  constructor
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨b,valid,rfl⟩ := (mem_matchingPolynomial_support B p).mp hp
    exact ⟨b,valid,(exponent_bitExponent b).symm⟩
  · rintro ⟨b,valid,rfl⟩
    exact ⟨bitExponent b,(bitExponent_mem_matchingPolynomial_support B b).mpr valid,
      exponent_bitExponent b⟩

end PEqualNP.ResolutionCover.NewtonFlow
