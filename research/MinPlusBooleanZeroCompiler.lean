import MinPlusZeroTest
import MinPlusMaxDual
import OptimizerSum
import PolynomialCliqueTransfer
import SharedMinusToUnitAffine

namespace PEqualNP.ResolutionCover.RationalSimulation

open PEqualNP.Outside.L_lib_823 (Cb)
open BinaryWeights (enabled oneTwoProbe)
open Polytope (point)

variable {V : Type} {s n : ℕ}

private theorem cap_one_zero_iff (C : MinPlus.Circuit V s) (x : V → ℝ)
    (nonnegative : ∀ i, 0 ≤ x i) :
    (C.capConstants 1).eval x (C.capConstants 1).output = 0 ↔ C.eval x C.output = 0 := by
  obtain ⟨lower, upper⟩ := MinPlus.capConstants_eval_bounds C 1 x nonnegative C.output
  change min (1 : ℝ) (C.eval x C.output) ≤ (C.capConstants 1).eval x (C.capConstants 1).output at lower
  change (C.capConstants 1).eval x (C.capConstants 1).output ≤ C.eval x C.output at upper
  constructor
  · intro zero
    rw [zero] at lower
    rcases le_total (C.eval x C.output) 1 with small | large
    · rw [min_eq_right small] at lower
      exact le_antisymm lower (C.eval_nonneg x nonnegative C.output)
    · rw [min_eq_left large] at lower
      norm_num at lower
  · intro zero
    exact le_antisymm (upper.trans_eq zero)
      ((C.capConstants 1).eval_nonneg x nonnegative (C.capConstants 1).output)

/-- Evaluate the zero-cost predicate with a polynomial-budget Boolean circuit.
The constant cap preserves zero, after which the dual's threshold is fixed. -/
theorem cb_zero_for_min_plus [Fintype V] (C : MinPlus.Circuit V s) (p R : Polynomial ℕ)
    (arity : Fintype.card V ≤ R.eval n) (budget : s ≤ p.eval (Fintype.card V)) :
    ∃ f, Cb V ((optimizerGatePolynomial (12*p+40) R).eval n) f ∧
      ∀ y, f y = true ↔ C.eval (MinPlus.zeroCosts y) C.output = 0 := by
  let P : Polynomial ℕ := 12*p+40
  let patched := C.capConstants 1
  obtain ⟨t, A, size, shape, run⟩ :=
    MinPlus.exists_shared_minus_dual patched (C.capConstants_bounded 1)
  obtain ⟨D, _, description, agreement⟩ := ScaledMaxPlus.exists_unit_affine_of_shared_minus A shape
  have capDescription : DescriptionBound D (P.eval (Fintype.card V)) := by
    apply ExplicitReal.descriptionBound_le description
    simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat]
    omega
  let wires : V → Bool ⊕ V := Sum.inr
  obtain ⟨f, compiled, test⟩ := cb_oneTwo_fraction wires D (P.eval (Fintype.card V)) 1
    capDescription 2 1 (by decide) (by decide) (by decide)
  have rounds : 1 ≤ 4 * Fintype.card V + 1 := by omega
  have small : Cb V ((optimizerGatePolynomial P R).eval n) f :=
    cb_mono_optimizerGatePolynomial arity capDescription rounds compiled
  refine ⟨f, small, ?_⟩
  intro y
  have complement : (fun i => 2 - oneTwoProbe wires y i) = MinPlus.zeroCosts y := by
    funext i
    cases bit : y i <;> norm_num [wires, oneTwoProbe, enabled, point, MinPlus.zeroCosts, bit]
  have nonnegative (i : V) : 0 ≤ MinPlus.zeroCosts y i := by
    cases bit : y i <;> norm_num [MinPlus.zeroCosts, bit]
  rw [test, agreement, run, complement]
  norm_num only [Int.cast_ofNat, Nat.cast_one, div_one, mul_one]
  rw [← cap_one_zero_iff C _ nonnegative]
  change 2 ≤ 2 - patched.eval (MinPlus.zeroCosts y) patched.output ↔
    patched.eval (MinPlus.zeroCosts y) patched.output = 0
  have evalNonneg := patched.eval_nonneg (MinPlus.zeroCosts y) nonnegative patched.output
  constructor
  · intro passes
    linarith only [passes, evalNonneg]
  · intro zero
    linarith only [zero]

end PEqualNP.ResolutionCover.RationalSimulation
