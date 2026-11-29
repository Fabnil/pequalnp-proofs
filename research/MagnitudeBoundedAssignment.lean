import RelativeDeficitAssignment

/-!
# A coefficient magnitude bound suffices for rounding binary assignments

Work in the deficit circuit of a monotone scaled max-plus circuit. Let a
be the number of maxima, d the number of inputs, U a bound for the cut
coefficients and W = 1 + (d+a)U. Each minimum has a zero-shift branch,
so true nonlinear operands and results are bounded by W^a.

Rounding on a geometric grid with ratio R and first positive level τ has
a one-sided mixed error bound at the final affine cut. The relative factor
is R^(2a) and the additive allowance is 2Λτ W^(a+1) for Λ ≥ R^(2a).
The assignment theorem chooses the grid explicitly and separates perfect
matchability from maximum matching size at most floor(n/2) for additive
error at most n/8 on binary weights. Only an upper bound for the cut
coefficients enters the grid.
-/

namespace PEqualNP.ResolutionCover.LevelCircuits

open AffineMonotone (Circuit CutInputs cutCoeff child)

variable {V : Type} {s : ℕ}

/-- A bound on the coefficients of the cuts used by the compiler. -/
structure BoundedCutCoefficients (C : Circuit V s) (U : ℝ) : Prop where
  operands : ∀ (g : ↥C.nonlinearGates) (f : ℝ × ℝ → ℝ) (mono : Monotone f)
    (l r : Fin g.val.val), C.gates g.val = .nonlinear f mono l r →
      (∀ b, cutCoeff C (child g.val l) b ≤ U) ∧
      (∀ b, cutCoeff C (child g.val r) b ≤ U)
  output : ∀ b, cutCoeff C C.output b ≤ U

noncomputable def cutMagnitude (C : Circuit V s) [Fintype V] (U : ℝ) : ℝ :=
  1 + ((Fintype.card V + C.nonlinearGates.card : ℕ) : ℝ) * U

theorem one_le_cutMagnitude (C : Circuit V s) [Fintype V] (U : ℝ) (nonneg : 0 ≤ U) :
    1 ≤ cutMagnitude C U := by
  simp only [cutMagnitude, le_add_iff_nonneg_right]
  exact mul_nonneg (Nat.cast_nonneg _) nonneg

theorem count_mul_add_one_le_cutMagnitude (C : Circuit V s) [Fintype V] (U : ℝ)
    (nonneg : 0 ≤ U) : (C.nonlinearGates.card : ℝ)*U + 1 ≤ cutMagnitude C U := by
  have count : (C.nonlinearGates.card : ℝ) ≤ ((Fintype.card V + C.nonlinearGates.card : ℕ) : ℝ) := by
    exact_mod_cast (show C.nonlinearGates.card ≤ Fintype.card V + C.nonlinearGates.card by omega)
  calc
    (C.nonlinearGates.card : ℝ)*U + 1 = 1 + (C.nonlinearGates.card : ℝ)*U := add_comm _ _
    _ ≤ cutMagnitude C U := add_le_add le_rfl (mul_le_mul_of_nonneg_right count nonneg)

private theorem nonlinear_rank_add_one_le (C : Circuit V s) (h : ↥C.nonlinearGates)
    (S : Finset (Fin s)) (contains : h.val ∈ S)
    (included : C.nonlinearGates.filter (fun i => i.val < h.val.val) ⊆ S) :
    nonlinearRank C h.val + 1 ≤ S.card := by
  let earlier := C.nonlinearGates.filter (fun i => i.val < h.val.val)
  have absent : h.val ∉ earlier := by simp [earlier]
  have card := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨contains, included⟩)
  rw [Finset.card_insert_of_notMem absent] at card
  exact card

theorem nonlinear_rank_lt (C : Circuit V s) (h : ↥C.nonlinearGates) (g : Fin s)
    (earlier : h.val.val < g.val) : nonlinearRank C h.val + 1 ≤ nonlinearRank C g := by
  change nonlinearRank C h.val + 1 ≤ (C.nonlinearGates.filter (fun i => i.val < g.val)).card
  refine nonlinear_rank_add_one_le C h _ (Finset.mem_filter.mpr ⟨h.property, earlier⟩) ?_
  intro j hj
  obtain ⟨present, below⟩ := Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr ⟨present, below.trans earlier⟩

theorem nonlinear_rank_cap (C : Circuit V s) (h : ↥C.nonlinearGates) :
    nonlinearRank C h.val + 1 ≤ C.nonlinearGates.card :=
  nonlinear_rank_add_one_le C h _ h.property (Finset.filter_subset _ _)

theorem counted_gate_shape (C : Circuit V s) (g : ↥C.nonlinearGates) :
    ∃ (f : ℝ × ℝ → ℝ) (mono : Monotone f) (l r : Fin g.val.val),
      C.gates g.val = .nonlinear f mono l r := by
  have nonlinear := (C.mem_nonlinearGates g.val).mp g.property
  cases gate : C.gates g.val with
  | input i => simp [AffineMonotone.Circuit.isNonlinear, gate] at nonlinear
  | affine bias weight nonneg => simp [AffineMonotone.Circuit.isNonlinear, gate] at nonlinear
  | nonlinear f mono l r => exact ⟨f, mono, l, r, rfl⟩

end PEqualNP.ResolutionCover.LevelCircuits

namespace PEqualNP.ResolutionCover.LevelCircuits

open scoped BigOperators

variable {V : Type} {s m : ℕ}

/-- A nonnegative lower estimate with multiplicative and additive error. -/
def MixedBound (p e rounded exactValue : ℝ) : Prop :=
  0 ≤ rounded ∧ rounded ≤ exactValue ∧ exactValue ≤ p * rounded + e

theorem MixedBound.weaken {p e q d u v : ℝ} (h : MixedBound p e u v)
    (factorLe : p ≤ q) (errorLe : e ≤ d) : MixedBound q d u v :=
  ⟨h.1, h.2.1, h.2.2.trans (add_le_add (mul_le_mul_of_nonneg_right factorLe h.1) errorLe)⟩

private theorem MixedBound.weight {p e u v c : ℝ} (h : MixedBound p e u v) (hc : 0 ≤ c) :
    MixedBound p (c * e) (c * u) (c * v) := by
  refine ⟨mul_nonneg hc h.1, mul_le_mul_of_nonneg_left h.2.1 hc, ?_⟩
  calc
    c * v ≤ c * (p * u + e) := mul_le_mul_of_nonneg_left h.2.2 hc
    _ = _ := by ring

/-- A cut keeps the common multiplicative factor and weights the individual additive errors. -/
theorem affine_cut_mixed [Fintype V] (C : AffineMonotone.Circuit V s) (A : Alphabet m)
    (u : Fin s) (x : V → Bool) (z : Bits V C.nonlinearGates m → Bool) (p : ℝ)
    (E : ↥C.nonlinearGates → ℝ) (factor : 1 ≤ p) (offset : 0 ≤ AffineMonotone.cutBias C u)
    (raw : ∀ v, z (.inl v) = x v)
    (earlier : ∀ h : ↥C.nonlinearGates, h.val.val ≤ u.val →
      MixedBound p (E h) (decodeInputs C A z (.inr h))
        (AffineMonotone.eval C (MonotoneReal.binary x) h.val)) :
    MixedBound p (cutError C E u) (cutValue C A u z)
      (AffineMonotone.eval C (MonotoneReal.binary x) u) := by
  let ideal : AffineMonotone.CutInputs C → ℝ :=
    Sum.elim (MonotoneReal.binary x) (fun h => AffineMonotone.eval C (MonotoneReal.binary x) h.val)
  have exactCut := AffineMonotone.cutAffine_eq_of_known C u (MonotoneReal.binary x) ideal
    (fun _ => rfl) (fun _ _ => rfl)
  let cap : AffineMonotone.CutInputs C → ℝ :=
    Sum.elim (fun _ => 0) (fun h => AffineMonotone.cutCoeff C u (.inr h) * E h)
  have coord (b : AffineMonotone.CutInputs C) :
      MixedBound p (cap b)
        (AffineMonotone.cutCoeff C u b * decodeInputs C A z b)
        (AffineMonotone.cutCoeff C u b * ideal b) := by
    have positive := AffineMonotone.cutCoeff_nonneg C u b
    cases b with
    | inl v =>
      have same : decodeInputs C A z (.inl v) = ideal (.inl v) := by
        simp [decodeInputs, ideal, MonotoneReal.binary, raw]
      rw [same]
      have nonneg : 0 ≤ ideal (.inl v) := by
        cases bit : x v <;> simp [ideal, MonotoneReal.binary, MonotoneReal.bitValue, bit]
      have bound : MixedBound p 0 (ideal (.inl v)) (ideal (.inl v)) :=
        ⟨nonneg, le_rfl, by
          simpa only [one_mul, add_zero] using mul_le_mul_of_nonneg_right factor nonneg⟩
      simpa [cap] using bound.weight positive
    | inr h =>
      by_cases seen : h.val.val ≤ u.val
      · exact (earlier h seen).weight positive
      · have zero := AffineMonotone.cutCoeff_zero_of_later C u h (Nat.lt_of_not_ge seen)
        simp [cap, zero, MixedBound]
  rw [cutValue, ← exactCut]
  refine ⟨add_nonneg offset (Finset.sum_nonneg fun b _ => (coord b).1),
    add_le_add le_rfl (Finset.sum_le_sum fun b _ => (coord b).2.1), ?_⟩
  calc
    _ ≤ p * AffineMonotone.cutBias C u +
        ∑ b, (p * (AffineMonotone.cutCoeff C u b * decodeInputs C A z b) + cap b) :=
      add_le_add (by simpa only [one_mul] using mul_le_mul_of_nonneg_right factor offset)
        (Finset.sum_le_sum fun b _ => (coord b).2.2)
    _ = _ := by
      have cap_total : (∑ b, cap b) = cutError C E u := by
        simp [Fintype.sum_sum_type, cap, cutError]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, cap_total, mul_add]
      ring

theorem round_mixed_bound (A : Alphabet (m + 1)) (R : ℝ) (ratio : 1 ≤ R)
    (zero : A.value 0 = 0)
    (spacing : ∀ j : Fin (m + 1), 0 < j.val → A.value j.succ ≤ R * A.value j.castSucc)
    {p e rounded exactValue : ℝ} (pNonneg : 0 ≤ p)
    (upper : rounded ≤ A.value (Fin.last (m + 1)))
    (bound : MixedBound p e rounded exactValue) :
    MixedBound (p * R) (e + p * A.value (0 : Fin (m + 1)).succ)
      (A.roundDown rounded) exactValue := by
  obtain ⟨nonneg, lower, upperError⟩ :=
    relative_roundDown_with_floor A R ratio zero spacing rounded upper bound.1
  refine ⟨nonneg, lower.trans bound.2.1, bound.2.2.trans ?_⟩
  calc
    p * rounded + e ≤ p * (R * A.roundDown rounded + A.value (0 : Fin (m + 1)).succ) + e :=
      add_le_add (mul_le_mul_of_nonneg_left upperError pNonneg) le_rfl
    _ = _ := by ring

/-- Adding nonnegative shifts before the minimum preserves a common error allowance. -/
theorem minPlus_propagate_mixed {p e u v x y a b : ℝ} (factor : 1 ≤ p)
    (firstNonneg : 0 ≤ a) (secondNonneg : 0 ≤ b)
    (left : MixedBound p e u x) (right : MixedBound p e v y) :
    MixedBound p e (AffineMonotone.minPlus a b (u, v)) (AffineMonotone.minPlus a b (x, y)) := by
  change MixedBound p e (min (u + a) (v + b)) (min (x + a) (y + b))
  refine ⟨le_min (add_nonneg left.1 firstNonneg) (add_nonneg right.1 secondNonneg),
    min_le_min (add_le_add left.2.1 le_rfl) (add_le_add right.2.1 le_rfl), ?_⟩
  have shifted {r t d : ℝ} (h : MixedBound p e r t) (hd : 0 ≤ d) :
      t + d ≤ p * (r + d) + e := by
    have scale : d ≤ p * d := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right factor hd
    calc
      t + d ≤ (p * r + e) + p * d := add_le_add h.2.2 scale
      _ = _ := by ring
  rcases le_total (u + a) (v + b) with first | second
  · rw [min_eq_left first]
    exact (min_le_left _ _).trans (shifted left firstNonneg)
  · rw [min_eq_right second]
    exact (min_le_right _ _).trans (shifted right secondNonneg)

theorem constant_cutError_le (C : AffineMonotone.Circuit V s) (u : Fin s) (U e : ℝ)
    (coeffCap : ∀ h : ↥C.nonlinearGates, AffineMonotone.cutCoeff C u (.inr h) ≤ U)
    (eNonneg : 0 ≤ e) :
    cutError C (fun _ => e) u ≤ (C.nonlinearGates.card : ℝ) * U * e := by
  unfold cutError
  calc
    _ ≤ ∑ _ : ↥C.nonlinearGates, U * e :=
      Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_right (coeffCap h) eNonneg
    _ = _ := by simp [nsmul_eq_mul, mul_assoc]

end PEqualNP.ResolutionCover.LevelCircuits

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

namespace PEqualNP.ResolutionCover.LevelCircuits

/-- The ordered grid consisting of zero and `τ * R^j` for `0 ≤ j ≤ m`. -/
noncomputable def geometricAlphabet (m : ℕ) {τ R : ℝ} (hτ : 0 < τ) (hR : 1 < R) :
    Alphabet (m + 1) where
  value := Fin.cases 0 (fun i => τ * R ^ i.val)
  strict := by
    intro i j hij
    cases i using Fin.cases with
    | zero =>
        cases j using Fin.cases with
        | zero => exact (lt_irrefl _ hij).elim
        | succ j =>
            simpa only [Fin.cases_zero, Fin.cases_succ] using
              mul_pos hτ (pow_pos (lt_trans zero_lt_one hR) j.val)
    | succ i =>
        cases j using Fin.cases with
        | zero => exact (Fin.not_lt_zero _ hij).elim
        | succ j =>
            have indexLt : i.val < j.val := Nat.lt_of_succ_lt_succ hij
            simpa only [Fin.cases_succ] using
              mul_lt_mul_of_pos_left (pow_lt_pow_right₀ hR indexLt) hτ

@[simp] theorem geometricAlphabet_zero (m : ℕ) {τ R : ℝ} (hτ : 0 < τ) (hR : 1 < R) :
    (geometricAlphabet m hτ hR).value 0 = 0 := rfl

@[simp] theorem geometricAlphabet_succ (m : ℕ) {τ R : ℝ} (hτ : 0 < τ) (hR : 1 < R)
    (i : Fin (m + 1)) : (geometricAlphabet m hτ hR).value i.succ = τ * R ^ i.val := rfl

theorem geometricAlphabet_firstPositive (m : ℕ) {τ R : ℝ} (hτ : 0 < τ) (hR : 1 < R) :
    (geometricAlphabet m hτ hR).value (0 : Fin (m + 1)).succ = τ := by
  rw [geometricAlphabet_succ, Fin.val_zero, pow_zero, mul_one]

theorem geometricAlphabet_top (m : ℕ) {τ R : ℝ} (hτ : 0 < τ) (hR : 1 < R) :
    (geometricAlphabet m hτ hR).value (Fin.last (m + 1)) = τ * R ^ m := by
  simpa only [Fin.succ_last, Fin.val_last] using
    geometricAlphabet_succ m hτ hR (Fin.last m)

theorem geometricAlphabet_spacing_eq (m : ℕ) {τ R : ℝ} (hτ : 0 < τ) (hR : 1 < R)
    (j : Fin (m + 1)) (hj : 0 < j.val) :
    (geometricAlphabet m hτ hR).value j.succ =
      R * (geometricAlphabet m hτ hR).value j.castSucc := by
  cases j using Fin.cases with
  | zero => exact (Nat.lt_irrefl 0 hj).elim
  | succ i =>
      simp only [Fin.castSucc_succ, geometricAlphabet_succ, Fin.val_succ, Fin.val_castSucc,
        pow_succ]
      ring

theorem geometricAlphabet_spacing (m : ℕ) {τ R : ℝ} (hτ : 0 < τ) (hR : 1 < R)
    (j : Fin (m + 1)) (hj : 0 < j.val) :
    (geometricAlphabet m hτ hR).value j.succ ≤
      R * (geometricAlphabet m hτ hR).value j.castSucc :=
  (geometricAlphabet_spacing_eq m hτ hR j hj).le

/-- An exponent whose grid reaches `H`, with exponent zero when `H ≤ τ`. -/
noncomputable def geometricCeilingIndex (τ R H : ℝ) : ℕ :=
  ⌈Real.log (max 1 (H / τ)) / Real.log R⌉₊

theorem geometricAlphabet_ceil_top {τ R : ℝ} (hτ : 0 < τ) (hR : 1 < R) (H : ℝ) :
    H ≤ (geometricAlphabet (geometricCeilingIndex τ R H) hτ hR).value
      (Fin.last (geometricCeilingIndex τ R H + 1)) := by
  rw [geometricAlphabet_top, mul_comm τ]
  have maxPos : 0 < max (1 : ℝ) (H / τ) := zero_lt_one.trans_le (le_max_left _ _)
  have logBound : Real.log (max 1 (H / τ)) ≤
      (geometricCeilingIndex τ R H : ℝ) * Real.log R :=
    (div_le_iff₀ (Real.log_pos hR)).mp (Nat.le_ceil _)
  have maxLe : max (1 : ℝ) (H / τ) ≤ R ^ geometricCeilingIndex τ R H :=
    (Real.log_le_log_iff maxPos (pow_pos (zero_lt_one.trans hR) _)).mp
      (by simpa only [Real.log_pow] using logBound)
  exact (div_le_iff₀ hτ).mp ((le_max_right _ _).trans maxLe)

end PEqualNP.ResolutionCover.LevelCircuits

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

namespace PEqualNP.ResolutionCover.LevelCircuits

open AffineMonotone (Circuit MaxOnly baseline eval)
open Assignment (Input Approximates BipartitePerfect AtMostMatched matrixWires matrix_assignment_caps)

variable {s m : ℕ}

theorem assignment_baseline_bounds (n r : ℕ) (C : Circuit (Input n r) s) (ε : ℝ)
    (approx : Approximates n r (fun w => eval C w C.output) ε) :
    (r : ℝ)*(n : ℝ)-ε ≤ baseline C C.output ∧
      baseline C C.output ≤ (r : ℝ)*(n : ℝ)+ε := by
  let x : (Fin n × Fin n) → Bool := fun _ => true
  have perfect : BipartitePerfect x := ⟨Equiv.refl _, fun _ => rfl⟩
  have capped : AtMostMatched n x := by
    intro p
    simp [x]
  have input : MonotoneReal.inputWeights (matrixWires n r) x = (fun _ => (1 : ℝ)) := by
    funext e
    rfl
  have caps := matrix_assignment_caps n r n (fun w => eval C w C.output) ε approx x
  rw [input] at caps
  exact ⟨caps.1 perfect, caps.2 capped⟩

/-- The perfect and capped assignment cases stay separated after both the
relative and additive errors of the bounded-magnitude compiler. -/
theorem mixed_deficit_assignment_gap (n r q : ℕ) (C : Circuit (Input n r) s)
    (maxOnly : MaxOnly C) (A : Alphabet (m+1)) (R Λ U : ℝ) (uNonneg : 0 ≤ U)
    (coefficients : BoundedCutCoefficients C.deficit U)
    (factor : 1 ≤ R) (factorCap : R^(2*C.deficit.nonlinearGates.card) ≤ Λ)
    (zero : A.value 0 = 0)
    (spacing : ∀ j : Fin (m+1), 0 < j.val → A.value j.succ ≤ R*A.value j.castSucc)
    (top : cutMagnitude C.deficit U^C.deficit.nonlinearGates.card ≤ A.value (Fin.last (m+1)))
    (ε : ℝ)
    (gap : (baseline C C.output - (r : ℝ)*(n : ℝ) + ε) * R^(2*C.deficit.nonlinearGates.card) +
      2*Λ*A.value (0 : Fin (m+1)).succ * cutMagnitude C.deficit U^(C.deficit.nonlinearGates.card+1) <
      baseline C C.output - (r : ℝ)*(q : ℝ) - ε)
    (approx : Approximates n r (fun w => eval C w C.output) ε) :
    ∃ P : Program (Input n r) C.deficit.nonlinearGates (m+1),
      ∀ x : (Fin n × Fin n) → Bool,
        (BipartitePerfect x → P.eval (fun e => !(x e.2)) = false) ∧
        (AtMostMatched q x → P.eval (fun e => !(x e.2)) = true) := by
  let a := C.deficit.nonlinearGates.card
  let p := R^(2*a)
  let e := 2*Λ*A.value (0 : Fin (m+1)).succ * cutMagnitude C.deficit U^(a+1)
  let low := baseline C C.output - (r : ℝ)*(n : ℝ) + ε
  let high := baseline C C.output - (r : ℝ)*(q : ℝ) - ε
  have positive : 0 < p := pow_pos (zero_lt_one.trans_le factor) _
  have separated : low < (high-e)/p := by
    apply (lt_div_iff₀ positive).mpr
    change low*p+e < high at gap
    linarith only [gap]
  let θ := (low + (high-e)/p)/2
  have lower : low < θ := by dsimp only [θ]; linarith only [separated]
  have upper : θ < (high-e)/p := by dsimp only [θ]; linarith only [separated]
  refine ⟨roundedCompile C.deficit A θ, fun x => ?_⟩
  let bits : Input n r → Bool := fun i => !(x i.2)
  have estimate : MixedBound p e (roundedValue C.deficit A θ bits)
      (eval C.deficit (MonotoneReal.binary bits) C.deficit.output) :=
    mixed_deficit_compilation C maxOnly A θ R Λ U uNonneg coefficients factor factorCap zero spacing top bits
  have caps := assignment_deficit_caps n r q C maxOnly ε approx x
  have accept := roundedCompile_accept C.deficit A θ bits
  constructor
  · intro perfect
    apply Bool.eq_false_iff.mpr
    intro passes
    exact (not_le_of_gt ((estimate.2.1.trans (caps.1 perfect)).trans_lt lower)) (accept.mp passes)
  · intro capped
    apply accept.mpr
    apply upper.le.trans
    apply (div_le_iff₀ positive).mpr
    have limit := (caps.2 capped).trans estimate.2.2
    rw [mul_comm (roundedValue C.deficit A θ bits) p]
    linarith only [limit]

end PEqualNP.ResolutionCover.LevelCircuits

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
