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

private theorem cap_succ_le_iff (C : MinPlus.Circuit V s) (x : V → ℝ)
    (nonnegative : ∀ i, 0 ≤ x i) (k : ℕ) :
    (C.capConstants (k+1)).eval x (C.capConstants (k+1)).output ≤ (k : ℝ) ↔
      C.eval x C.output ≤ (k : ℝ) := by
  obtain ⟨lower, upper⟩ := MinPlus.capConstants_eval_bounds C (k+1) x nonnegative C.output
  constructor
  · intro capped
    have bound := lower.trans capped
    rcases le_total (C.eval x C.output) ((k+1 : ℕ) : ℝ) with small | large
    · simpa only [min_eq_right small] using bound
    · rw [min_eq_left large] at bound
      have strict : (k : ℝ) < ((k+1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self k
      exact (not_lt_of_ge bound strict).elim
  · intro original
    exact upper.trans original

/-- Compile the predicate that the output cost is at most `k` on binary costs.
Capping constants at `k+1` keeps the comparison exact. -/
theorem cb_threshold_for_min_plus [Fintype V] (C : MinPlus.Circuit V s) (p R : Polynomial ℕ)
    (arity : Fintype.card V ≤ R.eval n) (budget : s ≤ p.eval (Fintype.card V))
    (k : ℕ) (threshold_cap : k ≤ Fintype.card V) :
    ∃ f, Cb V ((optimizerGatePolynomial (12*p+12*Polynomial.X+40) R).eval n) f ∧
      ∀ y, f y = true ↔ C.eval (MinPlus.zeroCosts y) C.output ≤ (k : ℝ) := by
  let P : Polynomial ℕ := 12*p+12*Polynomial.X+40
  let patched := C.capConstants (k+1)
  obtain ⟨t, A, size, shape, run⟩ :=
    MinPlus.exists_shared_minus_dual patched (C.capConstants_bounded (k+1))
  obtain ⟨D, _, description, agreement⟩ := ScaledMaxPlus.exists_unit_affine_of_shared_minus A shape
  have capDescription : DescriptionBound D (P.eval (Fintype.card V)) := by
    apply ExplicitReal.descriptionBound_le description
    simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
    omega
  let wires : V → Bool ⊕ V := Sum.inr
  let cut : ℤ := ((k+2 : ℕ) : ℤ)
  have numerator : cut.natAbs ≤ 2^(k+1) := by
    simpa only [cut, Int.natAbs_natCast] using (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n:=k+1)))
  obtain ⟨f, compiled, test⟩ := cb_oneTwo_fraction wires D (P.eval (Fintype.card V)) (k+1)
    capDescription cut 1 (by decide) numerator (Nat.one_le_two_pow)
  have rounds : k+1 ≤ 4 * Fintype.card V + 1 := by omega
  have small : Cb V ((optimizerGatePolynomial P R).eval n) f :=
    cb_mono_optimizerGatePolynomial arity capDescription rounds compiled
  refine ⟨f, small, ?_⟩
  intro y
  have complement : (fun i => 2 - oneTwoProbe wires y i) = MinPlus.zeroCosts y := by
    funext i
    cases bit : y i <;> norm_num [wires, oneTwoProbe, enabled, point, MinPlus.zeroCosts, bit]
  have nonnegative (i : V) : 0 ≤ MinPlus.zeroCosts y i := by
    cases bit : y i <;> norm_num [MinPlus.zeroCosts, bit]
  have cutValue : (cut : ℝ) / ((1 : ℕ) : ℝ) = (k : ℝ)+2 := by norm_num [cut]
  rw [test, cutValue, agreement, run, complement, ← cap_succ_le_iff C _ nonnegative k]
  push_cast
  constructor <;> intro bound <;> linarith only [bound]

end PEqualNP.ResolutionCover.RationalSimulation
