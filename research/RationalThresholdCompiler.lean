import RationalWordBounds
import IntegerCircuitCompiler

namespace PEqualNP.ResolutionCover.RationalSimulation

open PEqualNP.Outside.L_lib_823
open ExplicitReal

variable {V : Type} {s : ℕ}

def fractionMagnitudeBits (s d k b t : ℕ) : ℕ := rationalMagnitudeBits s d k b+t

private theorem fitsSigned_mono {a b : ℕ} (bound : a≤b) {z : ℤ}
    (fits : FitsSigned a z) : FitsSigned b z := by
  have monotone : (2:ℤ)^a ≤ (2:ℤ)^b := pow_le_pow_right₀ (by norm_num) bound
  exact ⟨(neg_le_neg monotone).trans fits.1, fits.2.trans_le monotone⟩

/-- Both products in the final fraction comparison fit after charging the
bit bound for the numerator and denominator of the threshold. -/
theorem fraction_threshold_fits (C : Circuit V s) (u : V → ℤ) (A B d k b t : ℕ)
    (aGe : 1≤A) (bGe : 1≤B) (coeff : C.CoeffBound (A:ℝ)) (bounded : ∀ a, (u a).natAbs≤B)
    (denWidth : C.commonDenom≤2^d) (baseWidth : magnitudeBase C A≤2^k) (inputWidth : B≤2^b)
    (g : Fin s) (p : ℤ) (q : ℕ) (qPos : 0<q) (pWidth : p.natAbs≤2^t) (qWidth : q≤2^t) :
    FitsSigned (fractionMagnitudeBits s d k b t) (p*(C.commonDenom:ℤ)^(g.val+1)) ∧
    FitsSigned (fractionMagnitudeBits s d k b t) ((q:ℤ)*intEval (C.integerize C.commonDenom) u g) := by
  have scaleBound : C.commonDenom^(g.val+1) ≤ 2^(d*(g.val+1)) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left denWidth _
  have budget : t+d*(g.val+1) < fractionMagnitudeBits s d k b t := by
    unfold fractionMagnitudeBits rationalMagnitudeBits
    have exponent : g.val+1 ≤ s := Nat.succ_le_of_lt g.isLt
    have smaller : d*(g.val+1) ≤ (d+k)*s := Nat.mul_le_mul (by omega) exponent
    omega
  have valueLt : (intEval (C.integerize C.commonDenom) u g).natAbs <
      2^(rationalMagnitudeBits s d k b) := by
    have bound := scaled_integer_magnitude_lt_two_pow _ C.commonDenom (magnitudeBase C A)
      B (g.val+1) d k b denWidth baseWidth inputWidth
      (integerized_trace_natAbs C u A B aGe bGe coeff bounded g)
    apply bound.trans_le
    unfold rationalMagnitudeBits
    have smaller : (d+k)*(g.val+1) ≤ (d+k)*s :=
      Nat.mul_le_mul_left _ (Nat.succ_le_of_lt g.isLt)
    exact Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.add_le_add_right (Nat.add_le_add_left smaller b) 1)
  constructor
  · apply fitsSigned_of_natAbs
    simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    calc
      _ ≤ 2^t * 2^(d*(g.val+1)) := Nat.mul_le_mul pWidth scaleBound
      _ < _ := by rw [← pow_add]; exact Nat.pow_lt_pow_right (by decide) budget
  · apply fitsSigned_of_natAbs
    simp only [Int.natAbs_mul, Int.natAbs_natCast]
    calc
      _ < q*2^(rationalMagnitudeBits s d k b) := Nat.mul_lt_mul_of_pos_left valueLt qPos
      _ ≤ 2^t * 2^(rationalMagnitudeBits s d k b) := Nat.mul_le_mul_right _ qWidth
      _ = _ := by rw [fractionMagnitudeBits, Nat.add_comm, pow_add]

/-- A bounded rational circuit and its threshold compile to a fan-in-two
Boolean predicate. The input wires encode the signed integer weights.
The bound counts all Boolean gates, including the final comparison. -/
theorem compile_fraction_threshold (C : Circuit V s) (A B d k b t : ℕ)
    (aGe : 1≤A) (bGe : 1≤B) (coeff : C.CoeffBound (A:ℝ))
    (denWidth : C.commonDenom≤2^d) (baseWidth : magnitudeBase C A≤2^k) (inputWidth : B≤2^b)
    (g : Fin s) (p : ℤ) (q : ℕ) (qPos : 0<q) (pWidth : p.natAbs≤2^t) (qWidth : q≤2^t) :
    let w := fractionMagnitudeBits s d k b t
    ∃ test : (InputBits V w → Bool) → Bool,
      Cb (InputBits V w) (wordThresholdCost (C.integerize C.commonDenom) w) test ∧
      ∀ u : V → ℤ, (∀ i, (u i).natAbs≤B) →
        test (encodeIntInput w u) = decide ((p:ℝ)/(q:ℝ) ≤ eval C (fun i => (u i:ℝ)) g) := by
  classical
  let w := fractionMagnitudeBits s d k b t
  let I := C.integerize C.commonDenom
  let left := p*(C.commonDenom:ℤ)^(g.val+1)
  refine ⟨thresholdWord I g left (q:ℤ), cb_integer_threshold I g left (q:ℤ), ?_⟩
  intro u bound
  have base := integerized_comparison_fits C u A B d k b aGe bGe coeff bound denWidth baseWidth inputWidth
  have fits : ComparisonFits I u w := fun j z member =>
    fitsSigned_mono (Nat.le_add_right _ _) (base j z member)
  obtain ⟨leftFits, rightFits⟩ :=
    fraction_threshold_fits C u A B d k b t aGe bGe coeff bound denWidth baseWidth inputWidth
      g p q qPos pWidth qWidth
  rw [thresholdWord_correct I g left (q:ℤ) u fits leftFits rightFits]
  rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
  exact (fraction_threshold_iff_integerize C u g p q qPos).symm

end PEqualNP.ResolutionCover.RationalSimulation
