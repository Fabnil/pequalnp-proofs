import BoundedLevelAssignment

/-!
# Monotone threshold programs for rounded real gates

Use an ordered real grid to round both operands and the answer of every counted
nonlinear gate. Each output level is computed by the same positive table as in
the exact compiler. Its bottom operand rank is unconditional, so the result
clips to the grid even when a perturbed operand falls outside the interval.

When the grid covers the true nonlinear signals on binary inputs, local
Lipschitz estimates and the coefficients of the intervening affine cuts bound
the accumulated error. A single affine comparison still separates the
perfect-versus-capped assignment promise if this error fits in the score gap.
-/

namespace PEqualNP.ResolutionCover.LevelCircuits

variable {m : ℕ}

private noncomputable def rankCandidates (A : Alphabet m) (y : ℝ) : Finset (Fin (m+1)) :=
  Finset.univ.filter (fun i => i = 0 ∨ A.value i ≤ y)

private theorem mem_rankCandidates (A : Alphabet m) (y : ℝ) (i : Fin (m+1)) :
    i ∈ rankCandidates A y ↔ i = 0 ∨ A.value i ≤ y := by
  simp [rankCandidates]

private theorem rankCandidates_nonempty (A : Alphabet m) (y : ℝ) :
    (rankCandidates A y).Nonempty :=
  ⟨0, (mem_rankCandidates A y 0).mpr (Or.inl rfl)⟩

/-- The largest index below the argument, with the first index available as a floor. -/
noncomputable def Alphabet.floorRank (A : Alphabet m) (y : ℝ) : Fin (m+1) :=
  (rankCandidates A y).max' (rankCandidates_nonempty A y)

noncomputable def Alphabet.roundDown (A : Alphabet m) (y : ℝ) : ℝ :=
  A.value (A.floorRank y)

theorem roundDown_mem (A : Alphabet m) (y : ℝ) : A.roundDown y ∈ Set.range A.value :=
  ⟨A.floorRank y, rfl⟩

private theorem floorRank_allowed (A : Alphabet m) (y : ℝ) :
    A.floorRank y = 0 ∨ A.value (A.floorRank y) ≤ y :=
  (mem_rankCandidates A y _).mp (Finset.max'_mem _ _)

private theorem rank_le_floorRank (A : Alphabet m) (y : ℝ) (i : Fin (m+1))
    (allowed : i = 0 ∨ A.value i ≤ y) : i ≤ A.floorRank y :=
  Finset.le_max' (rankCandidates A y) i ((mem_rankCandidates A y i).mpr allowed)

theorem level_le_roundDown_iff (A : Alphabet m) (y : ℝ) (i : Fin (m+1)) :
    A.value i ≤ A.roundDown y ↔ i = 0 ∨ A.value i ≤ y := by
  constructor
  · intro leRound
    rcases floorRank_allowed A y with first | allowed
    · have leRank : i ≤ A.floorRank y := A.strict.le_iff_le.mp leRound
      rw [first] at leRank
      exact Or.inl (le_antisymm leRank (Fin.zero_le _))
    · exact Or.inr (leRound.trans allowed)
  · intro allowed
    exact A.strict.monotone (rank_le_floorRank A y i allowed)

/-- Clipping to the alphabet and rounding down adds at most one level spacing to
the error relative to a point in the alphabet's interval. -/
theorem roundDown_error (A : Alphabet m) (δ : ℝ) (δNonneg : 0 ≤ δ)
    (spacing : ∀ t : Fin m, A.delta t ≤ δ) (y u : ℝ)
    (lower : A.value 0 ≤ u) (upper : u ≤ A.value (Fin.last m)) :
    |A.roundDown y - u| ≤ |y-u| + δ := by
  by_cases below : y < A.value 0
  · have first : A.floorRank y = 0 := by
      rcases floorRank_allowed A y with first | allowed
      · exact first
      · have lowValue := A.strict.monotone (Fin.zero_le (A.floorRank y))
        exact ((not_le_of_gt below) (lowValue.trans allowed)).elim
    rw [Alphabet.roundDown, first, abs_of_nonpos (sub_nonpos.mpr lower),
      abs_of_nonpos (sub_nonpos.mpr (below.le.trans lower))]
    linarith only [below, δNonneg]
  by_cases high : A.value (Fin.last m) ≤ y
  · have last : A.floorRank y = Fin.last m :=
      le_antisymm (Fin.le_last _) (rank_le_floorRank A y _ (Or.inr high))
    rw [Alphabet.roundDown, last, abs_of_nonneg (sub_nonneg.mpr upper),
      abs_of_nonneg (sub_nonneg.mpr (upper.trans high))]
    linarith only [high, δNonneg]
  have rounded_le : A.roundDown y ≤ y := by
    rcases floorRank_allowed A y with first | allowed
    · simpa only [Alphabet.roundDown, first] using le_of_not_gt below
    · exact allowed
  have notLast : A.floorRank y ≠ Fin.last m := by
    intro last
    exact high (by simpa only [Alphabet.roundDown, last] using rounded_le)
  let r : Fin m := ⟨(A.floorRank y).val, Fin.val_lt_last notLast⟩
  have base : r.castSucc = A.floorRank y := Fin.ext rfl
  have next : y < A.value r.succ := by
    apply lt_of_not_ge
    intro allowed
    have leRank := rank_le_floorRank A y r.succ (Or.inr allowed)
    rw [← base] at leRank
    exact (not_le_of_gt (Fin.castSucc_lt_succ (i := r))) leRank
  have discretization : |A.roundDown y-y| ≤ δ := by
    have gap := spacing r
    change A.value r.succ - A.value r.castSucc ≤ δ at gap
    rw [base] at gap
    change A.value r.succ - A.roundDown y ≤ δ at gap
    rw [abs_of_nonpos (sub_nonpos.mpr rounded_le)]
    linarith only [gap, next]
  calc
    _ ≤ |A.roundDown y-y| + |y-u| := abs_sub_le (A.roundDown y) y u
    _ ≤ _ := by linarith only [discretization]

end PEqualNP.ResolutionCover.LevelCircuits

namespace PEqualNP.ResolutionCover.LevelCircuits

variable {m : ℕ}

/-- The test at the least alphabet value is always enabled, including when the
unrounded operand lies below that value. Every higher test uses an ordinary comparison. -/
theorem table_roundDown_correct (A : Alphabet m) (f : ℝ × ℝ → ℝ) (mono : Monotone f)
    (y z : ℝ) (t : Fin m) :
    (∃ i j : Fin (m + 1), (i = 0 ∨ A.value i ≤ y) ∧ (j = 0 ∨ A.value j ≤ z) ∧
      A.value t.succ ≤ f (A.value i, A.value j)) ↔
      A.value t.succ ≤ A.roundDown (f (A.roundDown y, A.roundDown z)) := by
  have output_test := level_le_roundDown_iff A (f (A.roundDown y, A.roundDown z)) t.succ
  constructor
  · rintro ⟨i, j, left, right, value⟩
    have left_le := (level_le_roundDown_iff A y i).2 left
    have right_le := (level_le_roundDown_iff A z j).2 right
    exact output_test.2 (Or.inr (value.trans (mono ⟨left_le, right_le⟩)))
  · intro passed
    obtain ⟨i, left_eq⟩ := roundDown_mem A y
    obtain ⟨j, right_eq⟩ := roundDown_mem A z
    have value := (output_test.1 passed).resolve_left t.succ_ne_zero
    refine ⟨i, j, (level_le_roundDown_iff A y i).1 left_eq.le,
      (level_le_roundDown_iff A z j).1 right_eq.le, ?_⟩
    simpa only [left_eq, right_eq] using value

/-- Clipping limits the distance to an in-range true value. A Lipschitz bound for
the nonlinear gate then propagates the larger of the two input errors. -/
theorem binary_rounding_error (A : Alphabet m) (δ : ℝ) (δNonneg : 0 ≤ δ)
    (spacing : ∀ i : Fin m, A.delta i ≤ δ) (f : ℝ × ℝ → ℝ) (K : ℝ) (KNonneg : 0 ≤ K)
    (lip : ∀ a b : ℝ × ℝ, |f a - f b| ≤ K * max (|a.1 - b.1|) (|a.2 - b.2|))
    (x y u v : ℝ) (hxlo : A.value 0 ≤ u) (hxhi : u ≤ A.value (Fin.last m))
    (hylo : A.value 0 ≤ v) (hyhi : v ≤ A.value (Fin.last m))
    (flo : A.value 0 ≤ f (u, v)) (fhi : f (u, v) ≤ A.value (Fin.last m)) :
    |A.roundDown (f (A.roundDown x, A.roundDown y)) - f (u, v)| ≤
      δ + K * (δ + max (|x - u|) (|y - v|)) := by
  have xerr : |A.roundDown x - u| ≤ δ + |x - u| := by
    simpa only [add_comm] using roundDown_error A δ δNonneg spacing x u hxlo hxhi
  have yerr : |A.roundDown y - v| ≤ δ + |y - v| := by
    simpa only [add_comm] using roundDown_error A δ δNonneg spacing y v hylo hyhi
  have pairError : max (|A.roundDown x - u|) (|A.roundDown y - v|) ≤
      δ + max (|x - u|) (|y - v|) :=
    max_le (xerr.trans (add_le_add le_rfl (le_max_left _ _)))
      (yerr.trans (add_le_add le_rfl (le_max_right _ _)))
  have gateError : |f (A.roundDown x, A.roundDown y) - f (u, v)| ≤
      K * (δ + max (|x - u|) (|y - v|)) :=
    (lip (A.roundDown x, A.roundDown y) (u, v)).trans
      (mul_le_mul_of_nonneg_left pairError KNonneg)
  calc
    _ ≤ |f (A.roundDown x, A.roundDown y) - f (u, v)| + δ :=
      roundDown_error A δ δNonneg spacing (f (A.roundDown x, A.roundDown y)) (f (u, v)) flo fhi
    _ ≤ K * (δ + max (|x - u|) (|y - v|)) + δ := add_le_add gateError le_rfl
    _ = _ := add_comm _ _

end PEqualNP.ResolutionCover.LevelCircuits

namespace PEqualNP.ResolutionCover.Assignment

open scoped BigOperators

/-- Separate estimates on perfect and capped inputs before choosing a threshold. -/
theorem matrix_assignment_caps (n r q : ℕ) (F : (Input n r → ℝ) → ℝ) (ε : ℝ)
    (approx : Approximates n r F ε) (x : (Fin n × Fin n) → Bool) :
    (BipartitePerfect x →
      (r : ℝ)*(n : ℝ)-ε ≤ F (MonotoneReal.inputWeights (matrixWires n r) x)) ∧
    (AtMostMatched q x →
      F (MonotoneReal.inputWeights (matrixWires n r) x) ≤ (r : ℝ)*(q : ℝ)+ε) := by
  let w := MonotoneReal.inputWeights (matrixWires n r) x
  have weights (t : Input n r) : w t = MonotoneReal.bitValue (x t.2) := rfl
  have binary (t : Input n r) : w t = 0 ∨ w t = 1 := by
    rw [weights]
    cases x t.2 <;> simp [MonotoneReal.bitValue]
  have scores (P : Fin r → Equiv.Perm (Fin n)) : score w P =
      ∑ block : Fin r, ((Finset.univ.filter (fun i => x (i, P block i) = true)).card : ℝ) := by
    unfold score
    refine Finset.sum_congr rfl fun block _ => ?_
    simp only [weights, MonotoneReal.bitValue]
    rw [← Finset.sum_filter]
    simp
  obtain ⟨lower, ⟨P, upper⟩⟩ := approx w binary
  constructor
  · rintro ⟨p, edges⟩
    have witness := lower (fun _ => p)
    rw [scores] at witness
    have top : (r : ℝ)*(n : ℝ) ≤ F w+ε := by
      simpa [edges, nsmul_eq_mul] using witness
    change (r : ℝ)*(n : ℝ)-ε ≤ F w
    linarith
  · intro few
    have cap : score w P ≤ (r : ℝ)*(q : ℝ) := by
      rw [scores]
      calc
        _ ≤ ∑ _ : Fin r, (q : ℝ) := Finset.sum_le_sum fun block _ => Nat.cast_le.mpr (few (P block))
        _ = _ := by simp [nsmul_eq_mul]
    change F w ≤ (r : ℝ)*(q : ℝ)+ε
    linarith

end PEqualNP.ResolutionCover.Assignment

namespace PEqualNP.ResolutionCover.LevelCircuits

open scoped BigOperators

variable {V : Type} {s m : ℕ}

noncomputable def decodeInputs (C : AffineMonotone.Circuit V s) (A : Alphabet m)
    (z : Bits V C.nonlinearGates m → Bool) : AffineMonotone.CutInputs C → ℝ
  | .inl v => MonotoneReal.bitValue (z (.inl v))
  | .inr h => A.value 0 + ∑ t : Fin m, A.delta t * MonotoneReal.bitValue (z (.inr (h,t)))

noncomputable def cutValue [Fintype V] (C : AffineMonotone.Circuit V s) (A : Alphabet m)
    (g : Fin s) (z : Bits V C.nonlinearGates m → Bool) : ℝ :=
  AffineMonotone.cutBias C g + ∑ u, AffineMonotone.cutCoeff C g u * decodeInputs C A z u

theorem affineThreshold_reads [Fintype V] (C : AffineMonotone.Circuit V s) (A : Alphabet m)
    (g : Fin s) (θ : ℝ) (z : Bits V C.nonlinearGates m → Bool) :
    (affineThreshold C A g θ).accept z ↔ θ ≤ cutValue C A g z :=
  affineThreshold_accept_iff C A g θ z

private noncomputable def includeBottom (i : Fin (m+1)) {B : Type} (T : Threshold B) : Threshold B :=
  if i = 0 then ⟨0, fun _ => 0, fun _ => le_rfl⟩ else T

private theorem includeBottom_accept {B : Type} [Fintype B] (i : Fin (m+1)) (T : Threshold B)
    (z : B → Bool) : (includeBottom i T).accept z ↔ i = 0 ∨ T.accept z := by
  by_cases lowest : i = 0
  · simp [includeBottom, lowest, Threshold.accept]
  · simp [includeBottom, lowest]

/-- The lowest rank is unconditional so that out-of-range operands are clipped
before the finite table is read. All positive ranks keep their affine cutoff. -/
noncomputable def roundedCompile (C : AffineMonotone.Circuit V s) (A : Alphabet m) (θ : ℝ) :
    Program V C.nonlinearGates m :=
  let base := compile C A θ
  { base with
    left := fun g i => includeBottom i (base.left g i)
    right := fun g i => includeBottom i (base.right g i) }

noncomputable def roundedValue [Fintype V] (C : AffineMonotone.Circuit V s) (A : Alphabet m) (θ : ℝ)
    (x : V → Bool) : ℝ :=
  cutValue C A C.output ((roundedCompile C A θ).finalBits x)

theorem roundedCompile_accept [Fintype V] (C : AffineMonotone.Circuit V s) (A : Alphabet m) (θ : ℝ)
    (x : V → Bool) : (roundedCompile C A θ).eval x = true ↔ θ ≤ roundedValue C A θ x := by
  rw [Program.eval_true_iff]
  exact affineThreshold_reads C A C.output θ _

private theorem bool_eq_from_acceptance {b c : Bool} (accept : b = true ↔ c = true) : b = c := by
  cases b <;> cases c <;> simp_all

/-- The compiled level bits encode the result of rounding both operands,
applying the binary operation and rounding its answer. -/
theorem rounded_gate_value [Fintype V] (C : AffineMonotone.Circuit V s) (A : Alphabet m)
    (θ : ℝ) (x : V → Bool) (g : ↥C.nonlinearGates) (f : ℝ × ℝ → ℝ) (mono : Monotone f)
    (l r : Fin g.val.val) (gate : C.gates g.val = .nonlinear f mono l r) :
    let P := roundedCompile C A θ
    let z := P.priorBits x g
    decodeInputs C A (P.finalBits x) (.inr g) =
      A.roundDown (f (A.roundDown (cutValue C A (AffineMonotone.child g.val l) z),
        A.roundDown (cutValue C A (AffineMonotone.child g.val r) z))) := by
  dsimp only
  let P := roundedCompile C A θ
  let z := P.priorBits x g
  let y := cutValue C A (AffineMonotone.child g.val l) z
  let w := cutValue C A (AffineMonotone.child g.val r) z
  let j := A.floorRank (f (A.roundDown y, A.roundDown w))
  change decodeInputs C A (P.finalBits x) (.inr g) = A.value j
  have left (i : Fin (m+1)) : (P.left g i).accept z ↔ i = 0 ∨ A.value i ≤ y := by
    simp only [P, roundedCompile, includeBottom_accept, compile, gate, affineThreshold_reads, y]
  have right (i : Fin (m+1)) : (P.right g i).accept z ↔ i = 0 ∨ A.value i ≤ w := by
    simp only [P, roundedCompile, includeBottom_accept, compile, gate, affineThreshold_reads, w]
  have row (t : Fin m) (i k : Fin (m+1)) :
      P.table g t i k = true ↔ A.value t.succ ≤ f (A.value i,A.value k) := by
    simp [P, roundedCompile, compile, gate]
  have levels (t : Fin m) : P.level x g t = decide (A.value t.succ ≤ A.value j) := by
    apply bool_eq_from_acceptance
    rw [Program.level_true_iff]
    change (∃ i k, (P.left g i).accept z ∧ (P.right g k).accept z ∧ P.table g t i k = true) ↔ _
    simp only [left, right, row, decide_eq_true_eq]
    exact table_roundDown_correct A f mono y w t
  simp only [decodeInputs, Program.finalBits_inr]
  simp_rw [levels]
  exact reconstruct_level A j

end PEqualNP.ResolutionCover.LevelCircuits

namespace PEqualNP.ResolutionCover.LevelCircuits

open scoped BigOperators

variable {V : Type} {s m : ℕ}

/-- The error from the nonlinear coordinates of an affine cut, weighted by
their coefficients in that cut. -/
noncomputable def cutError (C : AffineMonotone.Circuit V s)
    (E : ↥C.nonlinearGates → ℝ) (u : Fin s) : ℝ :=
  ∑ h, AffineMonotone.cutCoeff C u (.inr h) * E h

private theorem affine_cut_error [Fintype V] (C : AffineMonotone.Circuit V s) (A : Alphabet m)
    (u : Fin s) (x : V → Bool) (z : Bits V C.nonlinearGates m → Bool)
    (E : ↥C.nonlinearGates → ℝ) (raw : ∀ v, z (.inl v) = x v)
    (errors : ∀ h : ↥C.nonlinearGates, h.val.val ≤ u.val →
      |decodeInputs C A z (.inr h) - AffineMonotone.eval C (MonotoneReal.binary x) h.val| ≤ E h) :
    |cutValue C A u z - AffineMonotone.eval C (MonotoneReal.binary x) u| ≤ cutError C E u := by
  let ideal : AffineMonotone.CutInputs C → ℝ :=
    Sum.elim (MonotoneReal.binary x) (fun h => AffineMonotone.eval C (MonotoneReal.binary x) h.val)
  have exactCut := AffineMonotone.cutAffine_eq_of_known C u (MonotoneReal.binary x) ideal
    (fun _ => rfl) (fun _ _ => rfl)
  let diff (b : AffineMonotone.CutInputs C) := decodeInputs C A z b - ideal b
  let cap : AffineMonotone.CutInputs C → ℝ :=
    Sum.elim (fun _ => 0) (fun h => AffineMonotone.cutCoeff C u (.inr h) * E h)
  have perCoord (b : AffineMonotone.CutInputs C) :
      |AffineMonotone.cutCoeff C u b * diff b| ≤ cap b := by
    cases b with
    | inl v =>
      have zero : diff (.inl v) = 0 := by simp [diff, ideal, decodeInputs, MonotoneReal.binary, raw]
      simp [zero, cap]
    | inr h =>
      by_cases earlier : h.val.val ≤ u.val
      · rw [abs_mul, abs_of_nonneg (AffineMonotone.cutCoeff_nonneg C u _)]
        exact mul_le_mul_of_nonneg_left (errors h earlier) (AffineMonotone.cutCoeff_nonneg C u _)
      · have zero := AffineMonotone.cutCoeff_zero_of_later C u h (Nat.lt_of_not_ge earlier)
        simp [cap, zero]
  have diffCut :
      cutValue C A u z - AffineMonotone.eval C (MonotoneReal.binary x) u =
        ∑ b, AffineMonotone.cutCoeff C u b * diff b := by
    rw [← exactCut, cutValue]
    simp only [diff, mul_sub, Finset.sum_sub_distrib]
    ring
  calc
    _ = |∑ b, AffineMonotone.cutCoeff C u b * diff b| := by rw [diffCut]
    _ ≤ ∑ b, |AffineMonotone.cutCoeff C u b * diff b| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ b, cap b := Finset.sum_le_sum fun b _ => perCoord b
    _ = cutError C E u := by simp [Fintype.sum_sum_type, cap, cutError]

def Within (A : Alphabet m) (u : ℝ) : Prop :=
  A.value 0 ≤ u ∧ u ≤ A.value (Fin.last m)

/-- The mesh covers the true nonlinear operands and answers on binary inputs.
Each local error allowance pays for both rounds and for the errors inherited
from the nonlinear coordinates of each operand. -/
structure RoundingCertificate (C : AffineMonotone.Circuit V s) (A : Alphabet m)
    (δ : ℝ) (E K : ↥C.nonlinearGates → ℝ) : Prop where
  meshNonneg : 0 ≤ δ
  spacing : ∀ i : Fin m, A.delta i ≤ δ
  gainNonneg : ∀ g, 0 ≤ K g
  boundary : ∀ (x : V → Bool) (g : ↥C.nonlinearGates) (f : ℝ × ℝ → ℝ) (mono : Monotone f)
    (l r : Fin g.val.val), C.gates g.val = .nonlinear f mono l r →
    Within A (AffineMonotone.eval C (MonotoneReal.binary x) (AffineMonotone.child g.val l)) ∧
    Within A (AffineMonotone.eval C (MonotoneReal.binary x) (AffineMonotone.child g.val r)) ∧
    Within A (AffineMonotone.eval C (MonotoneReal.binary x) g.val)
  lipschitz : ∀ (g : ↥C.nonlinearGates) (f : ℝ × ℝ → ℝ) (mono : Monotone f)
    (l r : Fin g.val.val), C.gates g.val = .nonlinear f mono l r →
    ∀ p q : ℝ × ℝ, |f p - f q| ≤ K g * max (|p.1 - q.1|) (|p.2 - q.2|)
  allowance : ∀ (g : ↥C.nonlinearGates) (f : ℝ × ℝ → ℝ) (mono : Monotone f)
    (l r : Fin g.val.val), C.gates g.val = .nonlinear f mono l r →
    δ + K g * (δ + max (cutError C E (AffineMonotone.child g.val l))
      (cutError C E (AffineMonotone.child g.val r))) ≤ E g

private theorem nonlinear_gate (C : AffineMonotone.Circuit V s) (g : ↥C.nonlinearGates) :
    ∃ (f : ℝ × ℝ → ℝ) (mono : Monotone f) (l r : Fin g.val.val),
      C.gates g.val = .nonlinear f mono l r := by
  have nonlinear := (C.mem_nonlinearGates g.val).mp g.property
  cases gate : C.gates g.val with
  | input i => simp [AffineMonotone.Circuit.isNonlinear, gate] at nonlinear
  | affine bias weight nonneg => simp [AffineMonotone.Circuit.isNonlinear, gate] at nonlinear
  | nonlinear f mono l r => exact ⟨f, mono, l, r, rfl⟩

/-- The Boolean table compiler approximates the original affine output with
error bounded by the weighted nonlinear allowances at the final cut. -/
theorem rounded_error [Fintype V] (C : AffineMonotone.Circuit V s) (A : Alphabet m)
    (θ δ : ℝ) (E K : ↥C.nonlinearGates → ℝ) (certificate : RoundingCertificate C A δ E K)
    (x : V → Bool) :
    |roundedValue C A θ x - AffineMonotone.eval C (MonotoneReal.binary x) C.output| ≤
      cutError C E C.output := by
  let P := roundedCompile C A θ
  let ideal := AffineMonotone.eval C (MonotoneReal.binary x)
  have localError : ∀ g : ↥C.nonlinearGates,
      |decodeInputs C A (P.finalBits x) (.inr g) - ideal g.val| ≤ E g := by
    suffices ∀ k : ℕ, ∀ g : ↥C.nonlinearGates, g.val.val = k →
        |decodeInputs C A (P.finalBits x) (.inr g) - ideal g.val| ≤ E g by
      exact fun g => this g.val.val g rfl
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro g index
      obtain ⟨f, mono, l, r, gate⟩ := nonlinear_gate C g
      let z := P.priorBits x g
      have operand (i : Fin g.val.val) :
          |cutValue C A (AffineMonotone.child g.val i) z - ideal (AffineMonotone.child g.val i)| ≤
            cutError C E (AffineMonotone.child g.val i) := by
        refine affine_cut_error C A _ x z E (fun _ => rfl) ?_
        intro h seen
        have earlier := seen.trans_lt (AffineMonotone.child_lt g.val i)
        have decodePrior : decodeInputs C A z (.inr h) = decodeInputs C A (P.finalBits x) (.inr h) := by
          simp only [decodeInputs, z, Program.priorBits_inr, ite_eq_left earlier, Program.finalBits_inr]
        rw [decodePrior]
        exact ih h.val.val (index ▸ earlier) h rfl
      have actual : ideal g.val =
          f (ideal (AffineMonotone.child g.val l), ideal (AffineMonotone.child g.val r)) := by
        dsimp only [ideal]
        rw [AffineMonotone.eval, gate]
      obtain ⟨left, right, output⟩ := certificate.boundary x g f mono l r gate
      change Within A (ideal _) at output
      rw [actual] at output
      have err := binary_rounding_error A δ certificate.meshNonneg certificate.spacing f
        (K g) (certificate.gainNonneg g) (certificate.lipschitz g f mono l r gate)
        (cutValue C A (AffineMonotone.child g.val l) z) (cutValue C A (AffineMonotone.child g.val r) z)
        (ideal (AffineMonotone.child g.val l)) (ideal (AffineMonotone.child g.val r))
        left.1 left.2 right.1 right.2 output.1 output.2
      change |decodeInputs C A ((roundedCompile C A θ).finalBits x) (.inr g) - ideal g.val| ≤ E g
      rw [rounded_gate_value C A θ x g f mono l r gate, actual]
      exact err.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (max_le_max (operand l) (operand r)))
        (certificate.gainNonneg g))).trans (certificate.allowance g f mono l r gate))
  exact affine_cut_error C A C.output x (P.finalBits x) E (fun _ => rfl) (fun g _ => localError g)

end PEqualNP.ResolutionCover.LevelCircuits

namespace PEqualNP.ResolutionCover.LevelCircuits

variable {s m : ℕ}

/-- The error allowance at the affine output can be combined with the
assignment approximation error before testing the perfect versus capped gap. -/
theorem rounded_bipartite_assignment_gap (n r q : ℕ)
    (C : AffineMonotone.Circuit (Assignment.Input n r) s) (A : Alphabet m)
    (δ : ℝ) (E K : ↥C.nonlinearGates → ℝ) (certificate : RoundingCertificate C A δ E K)
    (ε : ℝ) (gap : 2 * (ε + cutError C E C.output) < (r : ℝ) * ((n : ℝ) - (q : ℝ)))
    (approx : Assignment.Approximates n r (fun w => AffineMonotone.eval C w C.output) ε) :
    ∃ P : Program (Assignment.Input n r) C.nonlinearGates m,
      ∀ x : (Fin n × Fin n) → Bool,
        (Assignment.BipartitePerfect x → P.eval (fun e => x e.2) = true) ∧
        (Assignment.AtMostMatched q x → P.eval (fun e => x e.2) = false) := by
  let θ := (r : ℝ) * ((n : ℝ) + (q : ℝ)) / 2
  refine ⟨roundedCompile C A θ, fun x => ?_⟩
  let bits : Assignment.Input n r → Bool := fun e => x e.2
  let w := MonotoneReal.inputWeights (Assignment.matrixWires n r) x
  let y := roundedValue C A θ bits
  have err : |y - AffineMonotone.eval C w C.output| ≤ cutError C E C.output :=
    rounded_error C A θ δ E K certificate bits
  obtain ⟨errorLower, errorUpper⟩ := abs_le.mp err
  obtain ⟨positive, negative⟩ := Assignment.matrix_assignment_caps n r q _ ε approx x
  have test := roundedCompile_accept C A θ bits
  constructor
  · intro perfect
    apply test.2
    have low := positive perfect
    change θ ≤ y
    dsimp [θ] at *
    linarith [low]
  · intro capped
    apply Bool.eq_false_iff.mpr
    intro accepts
    have above := test.1 accepts
    have high := negative capped
    change θ ≤ y at above
    dsimp [θ] at *
    linarith [high]

end PEqualNP.ResolutionCover.LevelCircuits

namespace PEqualNP.ResolutionCover.LevelCircuits

open scoped BigOperators

variable {V : Type} {s m : ℕ}

noncomputable def cutMass (C : AffineMonotone.Circuit V s) (u : Fin s) : ℝ :=
  ∑ h : ↥C.nonlinearGates, AffineMonotone.cutCoeff C u (.inr h)

private def earlierNonlinear (C : AffineMonotone.Circuit V s) (u : Fin s) : Finset (Fin s) :=
  C.nonlinearGates.filter fun j => j.val < u.val

def nonlinearRank (C : AffineMonotone.Circuit V s) (u : Fin s) : ℕ :=
  (earlierNonlinear C u).card

noncomputable def nonexpansiveAllowance (C : AffineMonotone.Circuit V s) (δ : ℝ)
    (g : ↥C.nonlinearGates) : ℝ :=
  2 * δ * ((nonlinearRank C g.val + 1 : ℕ) : ℝ)

private theorem rank_succ_le_of_subset (C : AffineMonotone.Circuit V s)
    (h : ↥C.nonlinearGates) (S : Finset (Fin s)) (contains : h.val ∈ S)
    (preceding : earlierNonlinear C h.val ⊆ S) : nonlinearRank C h.val + 1 ≤ S.card := by
  have absent : h.val ∉ earlierNonlinear C h.val := by simp [earlierNonlinear]
  have sub : insert h.val (earlierNonlinear C h.val) ⊆ S :=
    Finset.insert_subset_iff.mpr ⟨contains, preceding⟩
  have card := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem absent] at card
  exact card

private theorem rank_succ_le_rank (C : AffineMonotone.Circuit V s) (h : ↥C.nonlinearGates)
    (g : Fin s) (earlier : h.val.val < g.val) : nonlinearRank C h.val + 1 ≤ nonlinearRank C g := by
  apply rank_succ_le_of_subset C h (earlierNonlinear C g)
  · exact Finset.mem_filter.mpr ⟨h.property, earlier⟩
  · intro j hj
    obtain ⟨present, below⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨present, below.trans earlier⟩

private theorem rank_succ_le_count (C : AffineMonotone.Circuit V s) (h : ↥C.nonlinearGates) :
    nonlinearRank C h.val + 1 ≤ C.nonlinearGates.card :=
  rank_succ_le_of_subset C h C.nonlinearGates h.property (Finset.filter_subset _ _)

/-- A bound on each nonlinear error that can affect this cut bounds their weighted sum. -/
private theorem cutError_le_mul_mass (C : AffineMonotone.Circuit V s)
    (E : ↥C.nonlinearGates → ℝ) (u : Fin s) (cap : ℝ)
    (earlier_bound : ∀ h : ↥C.nonlinearGates, h.val.val ≤ u.val → E h ≤ cap) :
    cutError C E u ≤ cap * cutMass C u := by
  unfold cutError cutMass
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun h _ => ?_
  by_cases earlier : h.val.val ≤ u.val
  · rw [mul_comm cap]
    exact mul_le_mul_of_nonneg_left (earlier_bound h earlier) (AffineMonotone.cutCoeff_nonneg C u _)
  · simp [AffineMonotone.cutCoeff_zero_of_later C u h (Nat.lt_of_not_ge earlier)]

private theorem operand_error_bound (C : AffineMonotone.Circuit V s) (δ : ℝ) (δNonneg : 0 ≤ δ)
    (g u : Fin s) (earlier : u.val < g.val) (mass : cutMass C u ≤ 1) :
    cutError C (nonexpansiveAllowance C δ) u ≤ 2 * δ * (nonlinearRank C g : ℝ) := by
  let cap : ℝ := 2 * δ * (nonlinearRank C g : ℝ)
  have cap_nonneg : 0 ≤ cap := by dsimp [cap]; positivity
  have allowances (h : ↥C.nonlinearGates) (seen : h.val.val ≤ u.val) :
      nonexpansiveAllowance C δ h ≤ cap := by
    have count := rank_succ_le_rank C h g (seen.trans_lt earlier)
    have count_real : ((nonlinearRank C h.val + 1 : ℕ) : ℝ) ≤ (nonlinearRank C g : ℝ) := by
      exact_mod_cast count
    exact mul_le_mul_of_nonneg_left count_real (by positivity)
  calc
    _ ≤ cap * cutMass C u := cutError_le_mul_mass C _ u cap allowances
    _ ≤ cap * 1 := mul_le_mul_of_nonneg_left mass cap_nonneg
    _ = _ := mul_one _

theorem nonexpansive_cutError_bound (C : AffineMonotone.Circuit V s) (δ : ℝ) (δNonneg : 0 ≤ δ)
    (u : Fin s) : cutError C (nonexpansiveAllowance C δ) u ≤
      2 * δ * (C.nonlinearGates.card : ℝ) * cutMass C u := by
  apply cutError_le_mul_mass
  intro h _
  have count_real : ((nonlinearRank C h.val + 1 : ℕ) : ℝ) ≤ (C.nonlinearGates.card : ℝ) := by
    exact_mod_cast rank_succ_le_count C h
  exact mul_le_mul_of_nonneg_left count_real (by positivity)

/-- Nonexpansive nonlinear gates with operand-cut masses at most one each
accumulate at most two mesh steps of additional error in topological order. -/
theorem nonexpansive_rounding_certificate (C : AffineMonotone.Circuit V s) (A : Alphabet m)
    (δ : ℝ) (δNonneg : 0 ≤ δ) (spacing : ∀ i : Fin m, A.delta i ≤ δ)
    (boundary : ∀ (x : V → Bool) (g : ↥C.nonlinearGates) (f : ℝ × ℝ → ℝ) (mono : Monotone f)
      (l r : Fin g.val.val), C.gates g.val = .nonlinear f mono l r →
      Within A (AffineMonotone.eval C (MonotoneReal.binary x) (AffineMonotone.child g.val l)) ∧
      Within A (AffineMonotone.eval C (MonotoneReal.binary x) (AffineMonotone.child g.val r)) ∧
      Within A (AffineMonotone.eval C (MonotoneReal.binary x) g.val))
    (lipschitz : ∀ (g : ↥C.nonlinearGates) (f : ℝ × ℝ → ℝ) (mono : Monotone f)
      (l r : Fin g.val.val), C.gates g.val = .nonlinear f mono l r →
      ∀ p q : ℝ × ℝ, |f p - f q| ≤ max (|p.1 - q.1|) (|p.2 - q.2|))
    (operandMass : ∀ (g : ↥C.nonlinearGates) (f : ℝ × ℝ → ℝ) (mono : Monotone f)
      (l r : Fin g.val.val), C.gates g.val = .nonlinear f mono l r →
      cutMass C (AffineMonotone.child g.val l) ≤ 1 ∧ cutMass C (AffineMonotone.child g.val r) ≤ 1) :
    RoundingCertificate C A δ (nonexpansiveAllowance C δ) (fun _ => 1) ∧
      cutError C (nonexpansiveAllowance C δ) C.output ≤
        2 * δ * (C.nonlinearGates.card : ℝ) * cutMass C C.output := by
  refine ⟨⟨δNonneg, spacing, fun _ => zero_le_one, boundary, ?_, ?_⟩,
    nonexpansive_cutError_bound C δ δNonneg C.output⟩
  · intro g f mono l r gate p q
    simpa only [one_mul] using lipschitz g f mono l r gate p q
  · intro g f mono l r gate
    obtain ⟨left_mass, right_mass⟩ := operandMass g f mono l r gate
    have left_error := operand_error_bound C δ δNonneg g.val (AffineMonotone.child g.val l)
      (AffineMonotone.child_lt g.val l) left_mass
    have right_error := operand_error_bound C δ δNonneg g.val (AffineMonotone.child g.val r)
      (AffineMonotone.child_lt g.val r) right_mass
    have error := max_le left_error right_error
    calc
      _ ≤ δ + 1 * (δ + 2 * δ * (nonlinearRank C g.val : ℝ)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl error) zero_le_one)
      _ = nonexpansiveAllowance C δ g := by
        simp only [nonexpansiveAllowance, Nat.cast_add, Nat.cast_one]
        ring

end PEqualNP.ResolutionCover.LevelCircuits
