import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace PEqualNP.CircuitLowerBounds.SparseDirectionFourier

variable {V Z : Type*} [Fintype V] [DecidableEq V] [AddCommGroup V] [Fintype Z]

omit [DecidableEq V] in
/-- The square of a mean equals mean translated autocorrelation, with
the two domain sizes cleared from the denominator. -/
theorem sum_autocorrelation (e : V → ℝ) :
    (∑ x : V, e x) ^ 2 = ∑ t : V, ∑ x : V, e x * e (x + t) := by
  rw [Finset.sum_comm, pow_two, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  exact congrArg (e x * ·) (Equiv.sum_comp (Equiv.addLeft x) e).symm

/-- Square energy of one character on all translates, in unnormalized sums. -/
theorem translate_energy (f : V → ℝ) (u : Z → V) (χ : Z → ℝ)
    (hχ : ∀ z, (χ z) ^ 2 = 1)
    (horth : ∀ (a b : V), ∑ x : V, f (x + a) * f (x + b) =
      if a = b then (Fintype.card V : ℝ) else 0)
    (hu : Function.Injective u) :
    ∑ x : V, (∑ z : Z, f (x + u z) * χ z) ^ 2 =
      (Fintype.card V : ℝ) * (Fintype.card Z : ℝ) := by
  classical
  calc
    _ = ∑ x : V, ∑ z : Z, ∑ w : Z,
        (χ z * χ w) * (f (x + u z) * f (x + u w)) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [pow_two, Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      apply Finset.sum_congr rfl
      intro w _
      ring
    _ = ∑ z : Z, ∑ w : Z,
        (χ z * χ w) * (∑ x : V, f (x + u z) * f (x + u w)) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro z _
      exact Finset.sum_comm
    _ = _ := by
      simp [horth, hu.eq_iff, ← pow_two, hχ, mul_comm]

def bitSign (b : ZMod 2) : ℝ := if b = 0 then 1 else -1

@[simp] theorem bitSign_zero : bitSign 0 = 1 := by simp [bitSign]

@[simp] theorem bitSign_one : bitSign 1 = -1 := by norm_num [bitSign]

private theorem zmod_two_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

private theorem bit_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem bitSign_add (a b : ZMod 2) : bitSign (a + b) = bitSign a * bitSign b := by
  rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl <;>
    simp only [zmod_two_add_self, zero_add, add_zero, bitSign_zero, bitSign_one,
      mul_one, mul_neg, neg_neg]

theorem bitSign_sq (a : ZMod 2) : (bitSign a) ^ 2 = 1 := by
  fin_cases a <;> norm_num [bitSign]

/-- A quadratic sign with nondegenerate polar form has orthogonal translates. -/
theorem quadratic_translate_orthogonal (q : V → ZMod 2) (B : V → V → ZMod 2)
    (polar : ∀ x y, q (x + y) = q x + q y + B x y)
    (add_left : ∀ x t y, B (x + t) y = B x y + B t y)
    (separate : ∀ a b, a ≠ b → ∃ t, B t a + B t b = 1) (a b : V) :
    ∑ x : V, bitSign (q (x + a)) * bitSign (q (x + b)) =
      if a = b then (Fintype.card V : ℝ) else 0 := by
  classical
  by_cases hab : a = b
  · subst b
    simp [← pow_two, bitSign_sq]
  · rw [ite_eq_right hab]
    obtain ⟨t, ht⟩ := separate a b hab
    let f : V → ℝ := fun x => bitSign (q (x + a)) * bitSign (q (x + b))
    have flip (x : V) : f (x + t) = -f x := by
      dsimp only [f]
      rw [← bitSign_add, ← bitSign_add]
      have phase (x : V) : q (x + a) + q (x + b) = q a + q b + B x a + B x b := by
        rw [polar x a, polar x b]
        calc
          _ = (q x + q x) + (q a + q b + B x a + B x b) := by abel
          _ = _ := by rw [zmod_two_add_self, zero_add]
      have key : q (x + t + a) + q (x + t + b) = q (x + a) + q (x + b) + 1 := by
        rw [phase (x + t), phase x, add_left x t a, add_left x t b, ← ht]
        abel
      rw [key, bitSign_add, bitSign_one, mul_neg, mul_one]
    change ∑ x : V, f x = 0
    have hs : ∑ x : V, f x = -(∑ x : V, f x) := by
      calc
        _ = ∑ x : V, f (x + t) := (Equiv.sum_comp (Equiv.addRight t) f).symm
        _ = _ := by simp [flip, Finset.sum_neg_distrib]
    exact eq_zero_of_neg_eq (by simpa using hs.symm)

/-- Average square energy along every injective embedding for a quadratic
sign with nondegenerate polar form. This applies to the Boolean inner product. -/
theorem quadratic_translate_energy (q : V → ZMod 2) (B : V → V → ZMod 2)
    (polar : ∀ x y, q (x + y) = q x + q y + B x y)
    (add_left : ∀ x t y, B (x + t) y = B x y + B t y)
    (separate : ∀ a b, a ≠ b → ∃ t, B t a + B t b = 1)
    (u : Z → V) (hu : Function.Injective u) (χ : Z → ZMod 2) :
    ∑ x : V, (∑ z : Z, bitSign (q (x + u z)) * bitSign (χ z)) ^ 2 =
      (Fintype.card V : ℝ) * (Fintype.card Z : ℝ) := by
  exact translate_energy (bitSign ∘ q) u (bitSign ∘ χ)
    (fun z => bitSign_sq (χ z)) (quadratic_translate_orthogonal q B polar add_left separate) hu

omit [Fintype V] [DecidableEq V] in
/-- A shift of a quadratic sign multiplies it by the sign of its polar derivative. -/
theorem quadratic_derivative (q : V → ZMod 2) (B : V → V → ZMod 2)
    (polar : ∀ x y, q (x + y) = q x + q y + B x y) (x y : V) :
    q x + q (x + y) = q y + B x y := by
  rw [polar]
  calc
    _ = (q x + q x) + (q y + B x y) := by abel
    _ = _ := by rw [zmod_two_add_self, zero_add]

variable {I : Type*} [Fintype I]

def dot (x y : I → ZMod 2) : ZMod 2 := ∑ i, x i * y i

private theorem dot_add_left (x t y : I → ZMod 2) :
    dot (x + t) y = dot x y + dot t y := by
  simp [dot, add_mul, Finset.sum_add_distrib]

private theorem dot_add_right (x y t : I → ZMod 2) :
    dot x (y + t) = dot x y + dot x t := by
  simp [dot, mul_add, Finset.sum_add_distrib]

def innerProduct (x : (I → ZMod 2) × (I → ZMod 2)) : ZMod 2 := dot x.1 x.2

def innerProductPolar (x y : (I → ZMod 2) × (I → ZMod 2)) : ZMod 2 :=
  dot x.1 y.2 + dot y.1 x.2

theorem innerProduct_is_quadratic (x y : (I → ZMod 2) × (I → ZMod 2)) :
    innerProduct (x + y) = innerProduct x + innerProduct y + innerProductPolar x y := by
  change dot (x.1 + y.1) (x.2 + y.2) = _
  unfold innerProduct innerProductPolar
  rw [dot_add_left, dot_add_right, dot_add_right]
  abel

theorem innerProduct_polar_separates (a b : (I → ZMod 2) × (I → ZMod 2))
    (hab : a ≠ b) : ∃ t, innerProductPolar t a + innerProductPolar t b = 1 := by
  classical
  have different : ∃ i, a.1 i ≠ b.1 i ∨ a.2 i ≠ b.2 i := by
    by_contra! h
    exact hab (Prod.ext (funext fun i => (h i).1) (funext fun i => (h i).2))
  obtain ⟨i, hi⟩ := different
  let spike : I → ZMod 2 := fun j => if j = i then 1 else 0
  have left (v : I → ZMod 2) : dot spike v = v i := by
    simp [dot, spike, ite_mul]
  have right (v : I → ZMod 2) : dot v spike = v i := by
    simp [dot, spike, mul_ite]
  have different_sum (a b : ZMod 2) (hne : a ≠ b) : a + b = 1 := by
    rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl <;> simp_all
  rcases hi with h | h
  · refine ⟨(0, spike), ?_⟩
    simp [innerProductPolar, right, show ∀ y : I → ZMod 2, dot 0 y = 0 by simp [dot],
      different_sum _ _ h]
  · refine ⟨(spike, 0), ?_⟩
    simp [innerProductPolar, left, show ∀ x : I → ZMod 2, dot x 0 = 0 by simp [dot],
      different_sum _ _ h]

/-- An IP instance of the translate-energy identity with no polar hypotheses. -/
theorem innerProduct_translate_energy [DecidableEq I] (u : Z → (I → ZMod 2) × (I → ZMod 2))
    (hu : Function.Injective u) (χ : Z → ZMod 2) :
    ∑ x : (I → ZMod 2) × (I → ZMod 2),
      (∑ z : Z, bitSign (innerProduct (x + u z)) * bitSign (χ z)) ^ 2 =
      (Fintype.card ((I → ZMod 2) × (I → ZMod 2)) : ℝ) * (Fintype.card Z : ℝ) := by
  classical
  refine quadratic_translate_energy innerProduct innerProductPolar innerProduct_is_quadratic
    (fun x t y => ?_) innerProduct_polar_separates u hu χ
  change dot (x.1 + t.1) y.2 + dot y.1 (x.2 + t.2) = _
  unfold innerProductPolar
  rw [dot_add_left, dot_add_right]
  abel

variable {K : Type*} [Fintype K] [DecidableEq I]

/-- The free direction for each pair adds its bit to both endpoint coordinates. -/
def matchedDirections (left right : K → I) (z : K → ZMod 2) (j : I) : ZMod 2 :=
  (∑ k, if j = left k then z k else 0) + (∑ k, if j = right k then z k else 0)

omit [Fintype I] in
/-- Disjoint pairs give independent directions, witnessed by their left endpoints. -/
theorem matchedDirections_injective (left right : K → I) (hl : Function.Injective left)
    (hdisjoint : ∀ i j, left i ≠ right j) : Function.Injective (matchedDirections left right) := by
  classical
  have read (z : K → ZMod 2) (k : K) : matchedDirections left right z (left k) = z k := by
    simp [matchedDirections, hdisjoint, hl.eq_iff]
  intro z w same
  funext k
  rw [← read z k, same, read w k]

/-- A row-support probe sees precisely the pairs whose endpoint readings differ. -/
theorem dot_matchedDirections (a : I → ZMod 2) (left right : K → I) (z : K → ZMod 2) :
    dot a (matchedDirections left right z) = ∑ k, (a (left k) + a (right k)) * z k := by
  have calc_sum (endpoints : K → I) : dot a (fun j => ∑ k, if j = endpoints k then z k else 0) =
      ∑ k, a (endpoints k) * z k := by
    simp only [dot, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    simp
  change dot a ((fun j => ∑ k, if j = left k then z k else 0) +
    (fun j => ∑ k, if j = right k then z k else 0)) = _
  rw [dot_add_right, calc_sum, calc_sum, ← Finset.sum_add_distrib]
  simp only [add_mul]

end PEqualNP.CircuitLowerBounds.SparseDirectionFourier
