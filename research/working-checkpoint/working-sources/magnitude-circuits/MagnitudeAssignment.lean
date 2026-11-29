import MagnitudeGap
import GeometricAlphabet

namespace PEqualNP.ResolutionCover.LevelCircuits

open AffineMonotone (Circuit MaxOnly baseline eval)
open Assignment (Input Approximates BipartitePerfect AtMostMatched)

private theorem assignment_grid_ratio_bounds (a : ℕ) :
    let R : ℝ := (5/4 : ℝ)^((2*((a : ℝ)+1))⁻¹)
    1 < R ∧ R^(2*a) ≤ 5/4 := by
  dsimp only
  let b : ℝ := 5/4
  let k : ℝ := 2*((a : ℝ)+1)
  have kPos : 0 < k := by dsimp only [k]; positivity
  have exponentLe : k⁻¹ * ((2*a : ℕ) : ℝ) ≤ 1 := by
    rw [mul_comm, ← div_eq_mul_inv]
    apply (div_le_iff₀ kPos).mpr
    dsimp only [k]
    push_cast
    linarith
  change 1 < b^k⁻¹ ∧ (b^k⁻¹)^(2*a) ≤ b
  refine ⟨Real.one_lt_rpow (by norm_num [b]) (inv_pos.mpr kPos), ?_⟩
  calc
    _ = b^(k⁻¹ * ((2*a : ℕ) : ℝ)) := by
      rw [Real.rpow_mul (by norm_num [b]), Real.rpow_natCast]
    _ ≤ b^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num [b]) exponentLe
    _ = _ := Real.rpow_one _

/-- The explicit geometric grid gives a matching-gap separator from a
coefficient cap. Its number of positive levels is the ceiling index plus one.
There is no condition on the least positive signal or on the signed biases. -/
theorem magnitude_bounded_binary_assignment {s : ℕ} (n : ℕ) (npos : 0 < n)
    (C : Circuit (Input n 1) s) (maxOnly : MaxOnly C) (U : ℝ) (uNonneg : 0 ≤ U)
    (coefficients : BoundedCutCoefficients C.deficit U) (ε : ℝ) (accuracy : ε ≤ (n : ℝ)/8)
    (approx : Approximates n 1 (fun w => eval C w C.output) ε) :
    let a := C.deficit.nonlinearGates.card
    let W := cutMagnitude C.deficit U
    let R : ℝ := (5/4 : ℝ)^((2*((a : ℝ)+1))⁻¹)
    let τ : ℝ := (n : ℝ)/(40*W^(a+1))
    let m := geometricCeilingIndex τ R (W^a)
    ∃ P : Program (Input n 1) C.deficit.nonlinearGates (m+1),
      ∀ x : (Fin n × Fin n) → Bool,
        (BipartitePerfect x → P.eval (fun e => !(x e.2)) = false) ∧
        (AtMostMatched (n/2) x → P.eval (fun e => !(x e.2)) = true) := by
  intro a W R τ m
  let Λ : ℝ := 5/4
  have positiveN : 0 < (n : ℝ) := by exact_mod_cast npos
  have Wpos : 0 < W := zero_lt_one.trans_le (one_le_cutMagnitude C.deficit U uNonneg)
  have τpos : 0 < τ := div_pos positiveN (mul_pos (by norm_num) (pow_pos Wpos _))
  obtain ⟨Rgt, Rcap⟩ := assignment_grid_ratio_bounds a
  let A := geometricAlphabet m τpos Rgt
  have meshError : 2*Λ*A.value (0 : Fin (m+1)).succ * W^(a+1) = (n : ℝ)/16 := by
    change 2*Λ*(geometricAlphabet m τpos Rgt).value (0 : Fin (m+1)).succ * W^(a+1) = _
    rw [geometricAlphabet_firstPositive]
    dsimp only [Λ, τ]
    field_simp [pow_ne_zero _ Wpos.ne']
    ring
  have top : W^a ≤ A.value (Fin.last (m+1)) := geometricAlphabet_ceil_top τpos Rgt _
  let P := baseline C C.output - (n : ℝ) + ε
  let N := baseline C C.output - ((n/2 : ℕ) : ℝ) - ε
  obtain ⟨baselineLower, baselineUpper⟩ := assignment_baseline_bounds n 1 C ε approx
  simp only [Nat.cast_one, one_mul] at baselineLower baselineUpper
  have Pnonneg : 0 ≤ P := by dsimp only [P]; linarith only [baselineLower]
  have Pupper : P ≤ (n : ℝ)/4 := by dsimp only [P]; linarith only [baselineUpper, accuracy]
  have qCap : 2*((n/2 : ℕ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (show 2*(n/2) ≤ n by omega)
  have difference : P + (n : ℝ)/4 ≤ N := by
    dsimp only [P, N]
    linarith only [qCap, accuracy]
  have gap : P * R^(2*a) + 2*Λ*A.value (0 : Fin (m+1)).succ*W^(a+1) < N := by
    rw [meshError]
    calc
      _ ≤ P*Λ + (n : ℝ)/16 := add_le_add (mul_le_mul_of_nonneg_left Rcap Pnonneg) le_rfl
      _ < N := by dsimp only [Λ]; linarith only [Pupper, difference, positiveN]
  exact mixed_deficit_assignment_gap n 1 (n/2) C maxOnly A R Λ U uNonneg coefficients
    Rgt.le Rcap (geometricAlphabet_zero m τpos Rgt) (geometricAlphabet_spacing m τpos Rgt) top ε
    (by simpa only [Nat.cast_one, one_mul] using gap) approx

end PEqualNP.ResolutionCover.LevelCircuits
