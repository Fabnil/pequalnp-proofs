import NewtonFlow
import Mathlib.Algebra.MvPolynomial.Basic

namespace PEqualNP.ResolutionCover.NewtonFlow

open MvPolynomial
open scoped Pointwise BigOperators

variable {V : Type} {s : Nat}

private def CoeffNonnegative (p : MvPolynomial V ℝ) : Prop :=
  ∀ a, 0 ≤ p.coeff a

private theorem coeff_nonnegative_add {p q : MvPolynomial V ℝ}
    (hp : CoeffNonnegative p) (hq : CoeffNonnegative q) : CoeffNonnegative (p + q) := by
  intro a
  simpa using add_nonneg (hp a) (hq a)

private theorem coeff_nonnegative_mul {p q : MvPolynomial V ℝ}
    (hp : CoeffNonnegative p) (hq : CoeffNonnegative q) : CoeffNonnegative (p * q) := by
  classical
  intro a
  rw [MvPolynomial.coeff_mul]
  exact Finset.sum_nonneg fun e _ => mul_nonneg (hp e.1) (hq e.2)

private theorem support_add_of_nonnegative {p q : MvPolynomial V ℝ}
    (hp : CoeffNonnegative p) (hq : CoeffNonnegative q) :
    (↑(p + q).support : Set (V →₀ ℕ)) = (↑p.support : Set (V →₀ ℕ)) ∪ ↑q.support := by
  ext a
  simp only [Finset.mem_coe,Set.mem_union,MvPolynomial.mem_support_iff]
  rw [show (p + q).coeff a = p.coeff a + q.coeff a from by simp]
  constructor
  · intro nonzero
    by_cases left : p.coeff a = 0
    · exact Or.inr (fun right => nonzero (by simp [left,right]))
    · exact Or.inl left
  · rintro (left | right)
    · exact ne_of_gt (add_pos_of_pos_of_nonneg (lt_of_le_of_ne (hp a) left.symm) (hq a))
    · exact ne_of_gt (add_pos_of_nonneg_of_pos (hp a) (lt_of_le_of_ne (hq a) right.symm))

private theorem support_mul_of_nonnegative {p q : MvPolynomial V ℝ}
    (hp : CoeffNonnegative p) (hq : CoeffNonnegative q) :
    (↑(p * q).support : Set (V →₀ ℕ)) = (↑p.support : Set (V →₀ ℕ)) + ↑q.support := by
  classical
  ext a
  constructor
  · intro ha
    have inSum : a ∈ p.support + q.support := MvPolynomial.support_mul p q ha
    obtain ⟨l,hl,r,hr,eq⟩ := Finset.mem_add.mp inSum
    exact Set.mem_add.mpr ⟨l,hl,r,hr,eq⟩
  · intro ha
    obtain ⟨l,hl,r,hr,rfl⟩ := Set.mem_add.mp ha
    apply MvPolynomial.mem_support_iff.mpr
    rw [MvPolynomial.coeff_mul]
    refine ne_of_gt (Finset.sum_pos' (fun e _ => mul_nonneg (hp e.1) (hq e.2))
      ⟨(l,r),Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl,?_⟩)
    exact mul_pos
      (lt_of_le_of_ne (hp l) (MvPolynomial.mem_support_iff.mp hl).symm)
      (lt_of_le_of_ne (hq r) (MvPolynomial.mem_support_iff.mp hr).symm)

namespace Circuit

/-- Evaluate the real polynomial at a gate. The external coefficients matter only at monomial
leaves and the dedicated zero leaves contribute no exponent. -/
noncomputable def evaluate (C : Circuit V s) (coefficient : Fin s → ℝ) (g : Fin s) :
    MvPolynomial V ℝ :=
  match C.gates g with
  | .zero => 0
  | .monomial a => MvPolynomial.monomial a (coefficient g)
  | .add l r => C.evaluate coefficient (child g l) + C.evaluate coefficient (child g r)
  | .mul l r => C.evaluate coefficient (child g l) * C.evaluate coefficient (child g r)
termination_by g.val
decreasing_by all_goals exact child_lt _ _

def LeafPositive (C : Circuit V s) (coefficient : Fin s → ℝ) : Prop :=
  ∀ g a, C.gates g = .monomial a → 0 < coefficient g

private theorem evaluate_spec (C : Circuit V s) (coefficient : Fin s → ℝ)
    (positive : C.LeafPositive coefficient) (g : Fin s) :
    CoeffNonnegative (C.evaluate coefficient g) ∧
      (↑(C.evaluate coefficient g).support : Set (V →₀ ℕ)) = C.monomials g := by
  classical
  cases kind : C.gates g with
  | zero =>
    rw [evaluate,monomials,kind]
    simp [CoeffNonnegative]
  | monomial a =>
    rw [evaluate,monomials,kind]
    have pos := positive g a kind
    refine ⟨?_,?_⟩
    · intro b
      rw [MvPolynomial.coeff_monomial]
      split
      · exact pos.le
      · exact le_rfl
    · rw [MvPolynomial.support_monomial,ite_eq_right pos.ne']
      exact Finset.coe_singleton _
  | add l r =>
    rw [evaluate,monomials,kind]
    have left := evaluate_spec C coefficient positive (child g l)
    have right := evaluate_spec C coefficient positive (child g r)
    refine ⟨coeff_nonnegative_add left.1 right.1,?_⟩
    rw [support_add_of_nonnegative left.1 right.1,left.2,right.2]
  | mul l r =>
    rw [evaluate,monomials,kind]
    have left := evaluate_spec C coefficient positive (child g l)
    have right := evaluate_spec C coefficient positive (child g r)
    refine ⟨coeff_nonnegative_mul left.1 right.1,?_⟩
    rw [support_mul_of_nonnegative left.1 right.1,left.2,right.2]
termination_by g.val
decreasing_by all_goals exact child_lt _ _

theorem evaluate_nonnegative (C : Circuit V s) (coefficient : Fin s → ℝ)
    (positive : C.LeafPositive coefficient) (g : Fin s) (a : V →₀ ℕ) :
    0 ≤ (C.evaluate coefficient g).coeff a :=
  (evaluate_spec C coefficient positive g).1 a

theorem support_evaluate (C : Circuit V s) (coefficient : Fin s → ℝ)
    (positive : C.LeafPositive coefficient) (g : Fin s) :
    (↑(C.evaluate coefficient g).support : Set (V →₀ ℕ)) = C.monomials g :=
  (evaluate_spec C coefficient positive g).2

theorem newton_eq_convexHull_support (C : Circuit V s) (coefficient : Fin s → ℝ)
    (positive : C.LeafPositive coefficient) (g : Fin s) :
    C.newton g = convexHull ℝ (exponent '' (↑(C.evaluate coefficient g).support :
      Set (V →₀ ℕ))) := by
  rw [support_evaluate C coefficient positive g]
  rfl

end Circuit

end PEqualNP.ResolutionCover.NewtonFlow
