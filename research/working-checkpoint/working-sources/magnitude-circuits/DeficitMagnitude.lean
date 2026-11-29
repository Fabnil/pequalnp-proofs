import MagnitudeSetup

namespace PEqualNP.ResolutionCover.LevelCircuits

open AffineMonotone (Circuit CutInputs MaxOnly child child_lt cutCoeff cutCoeff_nonneg
  cutCoeff_zero_of_later cutAffine_eq_of_known deficit_cutBias_zero deficit_nonlinear_shape
  deficitSlack minPlus eval)
open scoped BigOperators

variable {V : Type} {s : ℕ}

private theorem deficit_cut_upper [Fintype V] (C : Circuit V s) (U : ℝ) (uNonneg : 0 ≤ U)
    (x : V → Bool) (u : Fin s) (cap : ℝ) (capOne : 1 ≤ cap)
    (coefficients : ∀ b, cutCoeff C.deficit u b ≤ U)
    (earlier : ∀ h : ↥C.deficit.nonlinearGates, h.val.val ≤ u.val →
      eval C.deficit (MonotoneReal.binary x) h.val ≤ cap) :
    eval C.deficit (MonotoneReal.binary x) u ≤ cutMagnitude C.deficit U * cap := by
  let D := C.deficit
  let env : CutInputs D → ℝ :=
    Sum.elim (MonotoneReal.binary x) (fun h => eval D (MonotoneReal.binary x) h.val)
  have exactCut := cutAffine_eq_of_known D u (MonotoneReal.binary x) env
    (fun _ => rfl) (fun _ _ => rfl)
  have capNonneg : 0 ≤ cap := zero_le_one.trans capOne
  have term (b : CutInputs D) (value : env b ≤ cap) : cutCoeff D u b * env b ≤ U*cap := by
    exact (mul_le_mul_of_nonneg_left value (cutCoeff_nonneg D u b)).trans
      (mul_le_mul_of_nonneg_right (coefficients b) capNonneg)
  rw [← exactCut, deficit_cutBias_zero C u, zero_add]
  calc
    _ ≤ ∑ _ : CutInputs D, U*cap := by
      refine Finset.sum_le_sum fun b _ => ?_
      cases b with
      | inl v =>
        apply term (.inl v)
        apply le_trans _ capOne
        change MonotoneReal.bitValue (x v) ≤ 1
        cases bit : x v <;> norm_num [MonotoneReal.bitValue, bit]
      | inr h =>
        by_cases seen : h.val.val ≤ u.val
        · exact term (.inr h) (earlier h seen)
        · rw [cutCoeff_zero_of_later D u h (Nat.lt_of_not_ge seen), zero_mul]
          exact mul_nonneg uNonneg capNonneg
    _ = ((Fintype.card V + D.nonlinearGates.card : ℕ) : ℝ) * (U*cap) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, CutInputs,
        Fintype.card_sum, Fintype.card_coe]
    _ ≤ _ := by
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ capNonneg
      unfold cutMagnitude
      exact le_add_of_nonneg_left zero_le_one

private theorem deficit_magnitude_at_rank [Fintype V] (C : Circuit V s) (maxOnly : MaxOnly C)
    (U : ℝ) (uNonneg : 0 ≤ U) (coefficients : BoundedCutCoefficients C.deficit U)
    (x : V → Bool) (g : ↥C.deficit.nonlinearGates) (f : ℝ × ℝ → ℝ) (mono : Monotone f)
    (l r : Fin g.val.val) (gate : C.deficit.gates g.val = .nonlinear f mono l r) :
    let H := cutMagnitude C.deficit U ^ (nonlinearRank C.deficit g.val+1)
    eval C.deficit (MonotoneReal.binary x) (child g.val l) ≤ H ∧
    eval C.deficit (MonotoneReal.binary x) (child g.val r) ≤ H ∧
    eval C.deficit (MonotoneReal.binary x) g.val ≤ H := by
  let D := C.deficit
  let signal := eval D (MonotoneReal.binary x)
  let K := cutMagnitude D U
  have Kone : 1 ≤ K := one_le_cutMagnitude D U uNonneg
  let bounded (h : ↥D.nonlinearGates) :=
    ∀ (op : ℝ × ℝ → ℝ) (mon : Monotone op) (a b : Fin h.val.val),
      D.gates h.val = .nonlinear op mon a b →
      signal (child h.val a) ≤ K^(nonlinearRank D h.val+1) ∧
      signal (child h.val b) ≤ K^(nonlinearRank D h.val+1) ∧
      signal h.val ≤ K^(nonlinearRank D h.val+1)
  have allRanks : ∀ (n : ℕ) (h : ↥D.nonlinearGates), h.val.val = n → bounded h := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n previous =>
      intro h index op mon a b shape
      have past (j : ↥D.nonlinearGates) (earlier : j.val.val < h.val.val) :
          signal j.val ≤ K^nonlinearRank D h.val := by
        obtain ⟨op', mon', a', b', shape'⟩ := counted_gate_shape D j
        have bound := previous j.val.val (index ▸ earlier) j rfl op' mon' a' b' shape'
        exact bound.2.2.trans (pow_le_pow_right₀ Kone (nonlinear_rank_lt D j h.val earlier))
      have operand (p : Fin h.val.val) (coefficient : ∀ e, cutCoeff D (child h.val p) e ≤ U) :
          signal (child h.val p) ≤ K^(nonlinearRank D h.val+1) := by
        calc
          _ ≤ K * K^nonlinearRank D h.val := deficit_cut_upper C U uNonneg x (child h.val p)
            _ (one_le_pow₀ Kone) coefficient fun j seen => past j (seen.trans_lt (child_lt h.val p))
          _ = _ := by rw [pow_succ, mul_comm]
      obtain ⟨coeA, coeB⟩ := coefficients.operands h op mon a b shape
      have left := operand a coeA
      have right := operand b coeB
      refine ⟨left, right, ?_⟩
      obtain ⟨formula, _, _, shiftZero⟩ := deficit_nonlinear_shape C maxOnly h.val shape
      have value : signal h.val = min
          (signal (child h.val a) + deficitSlack C h.val a)
          (signal (child h.val b) + deficitSlack C h.val b) := by
        dsimp only [signal]
        rw [eval, shape]
        change op _ = _
        simp only [formula, minPlus]
      rw [value]
      rcases le_total (deficitSlack C h.val a) (deficitSlack C h.val b) with le | le
      · have zero : deficitSlack C h.val a = 0 := (min_eq_left le).symm.trans shiftZero
        rw [zero, add_zero]
        exact (min_le_left _ _).trans left
      · have zero : deficitSlack C h.val b = 0 := (min_eq_right le).symm.trans shiftZero
        rw [zero, add_zero]
        exact (min_le_right _ _).trans right
  exact allRanks g.val.val g rfl f mono l r gate

/-- Each nonlinear operand and output is bounded by one magnitude factor per
nonlinear gate, with affine chains accounted for by their cut coefficients. -/
theorem deficit_nonlinear_magnitude [Fintype V] (C : Circuit V s) (maxOnly : MaxOnly C)
    (U : ℝ) (uNonneg : 0 ≤ U) (coefficients : BoundedCutCoefficients C.deficit U)
    (x : V → Bool) (g : ↥C.deficit.nonlinearGates) (f : ℝ × ℝ → ℝ) (mono : Monotone f)
    (l r : Fin g.val.val) (gate : C.deficit.gates g.val = .nonlinear f mono l r) :
    let H := cutMagnitude C.deficit U ^ C.deficit.nonlinearGates.card
    eval C.deficit (MonotoneReal.binary x) (child g.val l) ≤ H ∧
    eval C.deficit (MonotoneReal.binary x) (child g.val r) ≤ H ∧
    eval C.deficit (MonotoneReal.binary x) g.val ≤ H := by
  obtain ⟨left, right, output⟩ := deficit_magnitude_at_rank C maxOnly U uNonneg coefficients x g f mono l r gate
  have cap := pow_le_pow_right₀ (one_le_cutMagnitude C.deficit U uNonneg) (nonlinear_rank_cap C.deficit g)
  exact ⟨left.trans cap, right.trans cap, output.trans cap⟩

end PEqualNP.ResolutionCover.LevelCircuits
