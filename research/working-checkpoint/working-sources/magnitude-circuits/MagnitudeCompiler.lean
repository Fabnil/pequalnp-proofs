import DeficitMagnitude
import MixedCut

namespace PEqualNP.ResolutionCover.LevelCircuits

open AffineMonotone (Circuit MaxOnly cutCoeff eval child)

variable {V : Type} {s m : ℕ}

/-- A geometric grid with a zero level handles arbitrarily small positive
signals. The floor losses use the coefficient bound, while the relative
factor counts only the maxima. -/
theorem mixed_deficit_compilation [Fintype V] (C : Circuit V s) (maxOnly : MaxOnly C)
    (A : Alphabet (m+1)) (θ R Λ U : ℝ) (uNonneg : 0 ≤ U)
    (coefficients : BoundedCutCoefficients C.deficit U)
    (factor : 1 ≤ R) (factorCap : R^(2*C.deficit.nonlinearGates.card) ≤ Λ)
    (zero : A.value 0 = 0)
    (spacing : ∀ j : Fin (m+1), 0 < j.val → A.value j.succ ≤ R * A.value j.castSucc)
    (top : cutMagnitude C.deficit U ^ C.deficit.nonlinearGates.card ≤ A.value (Fin.last (m+1)))
    (x : V → Bool) :
    MixedBound (R^(2*C.deficit.nonlinearGates.card))
      (2*Λ*A.value (0 : Fin (m+1)).succ * cutMagnitude C.deficit U^(C.deficit.nonlinearGates.card+1))
      (roundedValue C.deficit A θ x) (eval C.deficit (MonotoneReal.binary x) C.deficit.output) := by
  let D := C.deficit
  let a := D.nonlinearGates.card
  let W := cutMagnitude D U
  let τ := A.value (0 : Fin (m+1)).succ
  let allowance (j : ℕ) := 2*Λ*τ*W^j
  let P := roundedCompile D A θ
  let ideal := eval D (MonotoneReal.binary x)
  have factorRank (k : ℕ) : 1 ≤ R^k := one_le_pow₀ factor
  have factorOrder {j k : ℕ} (le : j ≤ k) : R^j ≤ R^k := pow_le_pow_right₀ factor le
  have magnitudeOne : 1 ≤ W := one_le_cutMagnitude D U uNonneg
  have topNonneg : 0 ≤ Λ := zero_le_one.trans ((factorRank _).trans factorCap)
  have floorNonneg : 0 ≤ τ := by
    change 0 ≤ A.value (0 : Fin (m+1)).succ
    rw [← zero]
    exact A.strict.monotone (Fin.zero_le _)
  have forcingNonneg : 0 ≤ 2*Λ*τ := mul_nonneg (mul_nonneg (by norm_num) topNonneg) floorNonneg
  have allowanceNonneg (j : ℕ) : 0 ≤ allowance j :=
    mul_nonneg forcingNonneg (pow_nonneg (zero_le_one.trans magnitudeOne) _)
  have allowanceMono : Monotone allowance := by
    intro j k le
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ magnitudeOne le) forcingNonneg
  have allowanceNext (j : ℕ) : (a : ℝ)*U*allowance j + 2*Λ*τ ≤ allowance (j+1) := by
    have forcingLe : 2*Λ*τ ≤ allowance j := by
      simpa only [allowance, pow_zero, mul_one] using allowanceMono (Nat.zero_le j)
    calc
      _ ≤ (a : ℝ)*U*allowance j + allowance j := add_le_add le_rfl forcingLe
      _ = ((a : ℝ)*U+1)*allowance j := by ring
      _ ≤ W*allowance j :=
        mul_le_mul_of_nonneg_right (count_mul_add_one_le_cutMagnitude D U uNonneg) (allowanceNonneg _)
      _ = _ := by dsimp only [allowance]; rw [pow_succ]; ring
  have localBound : ∀ g : ↥D.nonlinearGates,
      MixedBound (R^(2*(nonlinearRank D g.val+1))) (allowance (nonlinearRank D g.val+1))
        (decodeInputs D A (P.finalBits x) (.inr g)) (ideal g.val) := by
    suffices ∀ k : ℕ, ∀ g : ↥D.nonlinearGates, g.val.val = k →
        MixedBound (R^(2*(nonlinearRank D g.val+1))) (allowance (nonlinearRank D g.val+1))
          (decodeInputs D A (P.finalBits x) (.inr g)) (ideal g.val) by
      exact fun g => this g.val.val g rfl
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro g index
      obtain ⟨f, mono, l, r, gate⟩ := counted_gate_shape D g
      let z := P.priorBits x g
      let rank := nonlinearRank D g.val
      let p := R^(2*rank)
      let e := (a : ℝ)*U*allowance rank
      have rankCap : rank+1 ≤ C.deficit.nonlinearGates.card := nonlinear_rank_cap D g
      have stepOne : 1 ≤ p*R := by
        change 1 ≤ R^(2*rank)*R
        rw [← pow_succ]
        exact factorRank _
      have pCap : p ≤ Λ := (factorOrder (by omega)).trans factorCap
      have stepCap : p*R ≤ Λ := by
        change R^(2*rank)*R ≤ Λ
        rw [← pow_succ]
        exact (factorOrder (by omega)).trans factorCap
      have operand (i : Fin g.val.val) (bounded : ∀ b, cutCoeff D (child g.val i) b ≤ U) :
          MixedBound p e (cutValue D A (child g.val i) z) (ideal (child g.val i)) := by
        have estimate := affine_cut_mixed D A (child g.val i) x z p (fun _ => allowance rank)
          (factorRank _) (AffineMonotone.deficit_cutBias_zero C _).ge (fun _ => rfl)
          (fun h seen => by
            have earlier := seen.trans_lt (AffineMonotone.child_lt g.val i)
            have decodePrior : decodeInputs D A z (.inr h) =
                decodeInputs D A (P.finalBits x) (.inr h) := by
              simp only [decodeInputs, z, Program.priorBits_inr, ite_eq_left earlier, Program.finalBits_inr]
            rw [decodePrior]
            have rankLe : nonlinearRank D h.val+1 ≤ rank := nonlinear_rank_lt D h g.val earlier
            exact (ih h.val.val (index ▸ earlier) h rfl).weaken
              (factorOrder (Nat.mul_le_mul_left 2 rankLe)) (allowanceMono rankLe))
        exact estimate.weaken le_rfl
          (constant_cutError_le D _ U _ (fun h => bounded (.inr h)) (allowanceNonneg _))
      obtain ⟨coefLeft, coefRight⟩ := coefficients.operands g f mono l r gate
      obtain ⟨rangeLeft, rangeRight, rangeOutput⟩ :=
        deficit_nonlinear_magnitude C maxOnly U uNonneg coefficients x g f mono l r gate
      have roundedOperand (i : Fin g.val.val) (bounded : ∀ b, cutCoeff D (child g.val i) b ≤ U)
          (range : ideal (child g.val i) ≤ W^a) :
          MixedBound (p*R) (e+p*τ) (A.roundDown (cutValue D A (child g.val i) z))
            (ideal (child g.val i)) := by
        have estimate := operand i bounded
        exact round_mixed_bound A R factor zero spacing (zero_le_one.trans (factorRank _))
          (estimate.2.1.trans (range.trans top)) estimate
      have actual : ideal g.val = f (ideal (child g.val l), ideal (child g.val r)) := by
        dsimp only [ideal]
        rw [eval, gate]
      obtain ⟨same, leftNonneg, rightNonneg, _⟩ :=
        AffineMonotone.deficit_nonlinear_shape C maxOnly g.val gate
      have applyGate : MixedBound (p*R) (e+p*τ)
          (f (A.roundDown (cutValue D A (child g.val l) z),
              A.roundDown (cutValue D A (child g.val r) z))) (ideal g.val) := by
        rw [actual, same]
        exact minPlus_propagate_mixed stepOne leftNonneg rightNonneg
          (roundedOperand l coefLeft rangeLeft) (roundedOperand r coefRight rangeRight)
      have rounded := round_mixed_bound A R factor zero spacing (zero_le_one.trans stepOne)
        (applyGate.2.1.trans (rangeOutput.trans top)) applyGate
      have exponent : p*R*R = R^(2*(rank+1)) := by
        dsimp only [p]
        rw [← pow_succ, ← pow_succ]
        exact congrArg (fun j : ℕ => R^j) (by omega)
      have error : e+p*τ+(p*R)*τ ≤ allowance (rank+1) := by
        calc
          _ ≤ e+Λ*τ+Λ*τ := add_le_add
            (add_le_add le_rfl (mul_le_mul_of_nonneg_right pCap floorNonneg))
            (mul_le_mul_of_nonneg_right stepCap floorNonneg)
          _ = (a : ℝ)*U*allowance rank+2*Λ*τ := by dsimp only [e]; ring
          _ ≤ _ := allowanceNext rank
      change MixedBound (R^(2*(rank+1))) (allowance (rank+1))
        (decodeInputs D A ((roundedCompile D A θ).finalBits x) (.inr g)) (ideal g.val)
      rw [rounded_gate_value D A θ x g f mono l r gate, ← exponent]
      exact rounded.weaken le_rfl error
  have final := affine_cut_mixed D A D.output x (P.finalBits x) (R^(2*a)) (fun _ => allowance a)
    (factorRank _) (AffineMonotone.deficit_cutBias_zero C _).ge (fun _ => rfl)
    (fun g _ => by
      have rankLe : nonlinearRank D g.val+1 ≤ a := nonlinear_rank_cap D g
      exact (localBound g).weaken (factorOrder (Nat.mul_le_mul_left 2 rankLe)) (allowanceMono rankLe))
  apply final.weaken le_rfl
  calc
    _ ≤ (a : ℝ)*U*allowance a :=
      constant_cutError_le D _ U _ (fun h => coefficients.output (.inr h)) (allowanceNonneg _)
    _ ≤ (a : ℝ)*U*allowance a+2*Λ*τ := le_add_of_nonneg_right forcingNonneg
    _ ≤ _ := allowanceNext a

end PEqualNP.ResolutionCover.LevelCircuits
