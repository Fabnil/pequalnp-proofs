import RationalTraceBounds
import IntegerCircuitWords

namespace PEqualNP.ResolutionCover.RationalSimulation

open ExplicitReal

variable {V : Type} {s : ℕ}

def magnitudeBase (C : Circuit V s) (A : ℕ) : ℕ := A*(C.readCount+2)

private theorem magnitudeBase_ge_one (C : Circuit V s) (A : ℕ) (aGe : 1≤A) :
    1 ≤ magnitudeBase C A := by
  unfold magnitudeBase
  exact Nat.mul_le_mul aGe (by omega : 1≤C.readCount+2)

private theorem real_bound_on_int_inputs (C : Circuit V s) (u : V → ℤ) (A B : ℕ)
    (aGe : 1≤A) (bGe : 1≤B) (coeff : C.CoeffBound (A:ℝ)) (bounded : ∀ a, (u a).natAbs≤B)
    (g : Fin s) :
    |eval C (fun v => (u v:ℝ)) g| ≤ (B:ℝ)*((magnitudeBase C A:ℕ):ℝ)^(g.val+1) := by
  have inputReal (v : V) : |(u v:ℝ)| ≤ (B:ℝ) := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast bounded v
  have h := eval_abs_le_pow C (fun v => (u v:ℝ)) (A:ℝ) (B:ℝ)
    (by exact_mod_cast aGe) (by exact_mod_cast bGe) coeff inputReal g
  simpa only [magnitudeBase, Nat.cast_mul] using h

theorem integerized_trace_natAbs (C : Circuit V s) (u : V → ℤ) (A B : ℕ)
    (aGe : 1≤A) (bGe : 1≤B) (coeff : C.CoeffBound (A:ℝ)) (bounded : ∀ a, (u a).natAbs≤B)
    (g : Fin s) :
    (intEval (C.integerize C.commonDenom) u g).natAbs ≤ B*(C.commonDenom*magnitudeBase C A)^(g.val+1) :=
  scaled_integer_magnitude _ _ _ _ _ _ (eval_commonDenom C u g)
    (real_bound_on_int_inputs C u A B aGe bGe coeff bounded g)

private theorem aligned_child_natAbs (C : Circuit V s) (u : V → ℤ) (A B : ℕ)
    (aGe : 1≤A) (bGe : 1≤B) (coeff : C.CoeffBound (A:ℝ)) (bounded : ∀ a, (u a).natAbs≤B)
    (g : Fin s) (a : Fin g.val) :
    (alignment C.commonDenom (g.val+1) a.val *
      intEval (C.integerize C.commonDenom) u (child g a)).natAbs ≤
      B*(C.commonDenom*magnitudeBase C A)^(g.val+1) := by
  have exactRead : (↑(alignment C.commonDenom (g.val+1) a.val *
      intEval (C.integerize C.commonDenom) u (child g a)):ℝ) =
    (C.commonDenom:ℝ)^(g.val+1)*eval C (fun v => (u v:ℝ)) (child g a) := by
    apply cast_align_mul
    · omega
    · exact eval_commonDenom C u (child g a)
  have baseGe : (1:ℝ) ≤ (magnitudeBase C A:ℝ) := by
    exact_mod_cast magnitudeBase_ge_one C A aGe
  have bound := real_bound_on_int_inputs C u A B aGe bGe coeff bounded (child g a)
  have exponent : (child g a).val+1≤g.val+1 := Nat.succ_le_succ (child_lt g a).le
  exact scaled_integer_magnitude _ _ _ _ _ _ exactRead
    (bound.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ baseGe exponent) (Nat.cast_nonneg _)))

/-- The same bound controls every value passed to a comparison, including
the operands before applying a clamp. -/
theorem integerized_comparison_natAbs (C : Circuit V s) (u : V → ℤ) (A B : ℕ)
    (aGe : 1≤A) (bGe : 1≤B) (coeff : C.CoeffBound (A:ℝ)) (bounded : ∀ a, (u a).natAbs≤B)
    (g : Fin s) (z : ℤ)
    (member : z ∈ compareOperands ((C.integerize C.commonDenom).gates g)
      (fun a => intEval (C.integerize C.commonDenom) u (child g a))) :
    z.natAbs ≤ B*(C.commonDenom*magnitudeBase C A)^(g.val+1) := by
  rw [integerize_gate] at member
  have align := aligned_child_natAbs C u A B aGe bGe coeff bounded g
  cases form : C.gates g with
  | input v => simp [form, Gate.integerize, compareOperands] at member
  | affine b terms => simp [form, Gate.integerize, compareOperands] at member
  | neg a => simp [form, Gate.integerize, compareOperands] at member
  | clamp a =>
    simp only [form, Gate.integerize, compareOperands, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · simp only [Int.natAbs_pow, Int.natAbs_natCast]
      calc
        _ ≤ (C.commonDenom*magnitudeBase C A)^(g.val+1) := Nat.pow_le_pow_left
          (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left C.commonDenom (magnitudeBase_ge_one C A aGe)) _
        _ ≤ _ := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right _ bGe
    · simp
    · exact align a
  | minimum a b =>
    simp only [form, Gate.integerize, compareOperands, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact align a
    · exact align b
  | maximum a b =>
    simp only [form, Gate.integerize, compareOperands, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact align a
    · exact align b

/-- Denominator, coefficient, and input bounds give a single magnitude
width for all gates, including their comparisons. -/
def rationalMagnitudeBits (s d k b : ℕ) : ℕ := b+(d+k)*s+1

theorem integerized_comparison_fits (C : Circuit V s) (u : V → ℤ) (A B d k b : ℕ)
    (aGe : 1≤A) (bGe : 1≤B) (coeff : C.CoeffBound (A:ℝ)) (bounded : ∀ a, (u a).natAbs≤B)
    (denWidth : C.commonDenom≤2^d) (baseWidth : magnitudeBase C A≤2^k) (inputWidth : B≤2^b) :
    ComparisonFits (C.integerize C.commonDenom) u (rationalMagnitudeBits s d k b) := by
  intro g z member
  apply fitsSigned_of_natAbs
  have small := scaled_integer_magnitude_lt_two_pow z C.commonDenom (magnitudeBase C A)
    B (g.val+1) d k b denWidth baseWidth inputWidth
    (integerized_comparison_natAbs C u A B aGe bGe coeff bounded g z member)
  unfold rationalMagnitudeBits
  have mult : (d+k)*(g.val+1) ≤ (d+k)*s :=
    Nat.mul_le_mul_left _ (Nat.succ_le_of_lt g.isLt)
  exact small.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.add_le_add_right (Nat.add_le_add_left mult b) 1))

end PEqualNP.ResolutionCover.RationalSimulation
