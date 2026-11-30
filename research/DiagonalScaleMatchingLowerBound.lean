import ScaledPositiveNegationMatchingLowerBound

/-!
# Fixed-board 3DM with finite-range complements at arbitrary depth

Uniform positive rescalings expose several copies of the same binary test
problem on one board. The intervals are ordered on the diagonal of weight
space. A constant interval for the complement outputs preserves the score
gap and the number of counted gates. The board size is independent of the
number of intervals. On the entire positive unit cube the complement count
can be arbitrary, provided each complement has finite range on the diagonal.
-/

set_option maxHeartbeats 1400000

namespace PEqualNP.ResolutionCover.BinaryWeights

/-- All input weights are positive and at most one. -/
def PositiveUnitWeights {V : Type} (w : V → ℝ) : Prop :=
  ∀ t, 0 < w t ∧ w t ≤ 1

/-- Codes for the equally spaced positive levels up to one. -/
def DyadicUnitWeights {V : Type} (precision : ℕ) (w : V → ℝ) : Prop :=
  ∀ t, ∃ a : ℕ, 0 < a ∧ a ≤ 2^precision ∧ w t = (a : ℝ) / ((2^precision : ℕ) : ℝ)

theorem DyadicUnitWeights.positiveUnit {V : Type} {precision : ℕ} {w : V → ℝ}
    (dyadic : DyadicUnitWeights precision w) : PositiveUnitWeights w := by
  intro t
  obtain ⟨a, positive, upper, same⟩ := dyadic t
  have denominator : (0 : ℝ) < ((2^precision : ℕ) : ℝ) := by positivity
  rw [same]
  exact ⟨div_pos (by exact_mod_cast positive) denominator,
    (div_le_one denominator).mpr (by exact_mod_cast upper)⟩

/-- The scalar inputs used to find an interval where complements are fixed. -/
def PositiveUnitDiagonal {V : Type} (w : V → ℝ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ ∀ t, w t = a

theorem PositiveUnitDiagonal.positiveUnit {V : Type} {w : V → ℝ}
    (diagonal : PositiveUnitDiagonal w) : PositiveUnitWeights w := by
  obtain ⟨a, positive, upper, constant⟩ := diagonal
  intro t
  rw [constant t]
  exact ⟨positive, upper⟩

end PEqualNP.ResolutionCover.BinaryWeights

namespace PEqualNP.ResolutionCover.InternalNot

open scoped BigOperators

variable {V : Type} {s : ℕ}

/-- The finite level sets may be chosen separately for every complement. -/
def Circuit.FiniteNotRangeOn (C : Circuit V s) (legal : (V → ℝ) → Prop) : Prop :=
  ∀ g ∈ C.notGates, ∃ allowed : Finset ℝ, ∀ w, legal w → eval C w g ∈ allowed

theorem finite_range_of_boolean (C : Circuit V s) (legal : (V → ℝ) → Prop)
    (bits : ∀ w, legal w → ∀ g ∈ C.notGates, eval C w g = 0 ∨ eval C w g = 1) :
    C.FiniteNotRangeOn legal := by
  classical
  intro g neg
  exact ⟨{0,1}, fun w valid => by simpa using bits w valid g neg⟩

theorem exists_interval_budget_of_finite_range (C : Circuit V s) (legal : (V → ℝ) → Prop)
    (finite : C.FiniteNotRangeOn legal) : ∃ r, C.IntervalBudget legal r := by
  classical
  let levels (g : Fin s) : Finset ℝ := if h : g ∈ C.notGates then (finite g h).choose else ∅
  let cap (i : Fin s) : ℕ := ∑ g ∈ C.notGates.filter (fun g => wireNotDepth C g = i.val+1),
    ((levels g).card - 1)
  refine ⟨∏ i, (cap i+1), Or.inr ⟨s, cap, ⟨levels, ⟨?_, fun _ => le_rfl⟩, ?_⟩, le_rfl⟩⟩
  · intro g neg
    exact (wireNotDepth_le_notCount C g).trans (by simpa using C.notGates.card_le_univ)
  · intro w valid g neg
    simpa only [levels, dite_eq_left neg] using (finite g neg).choose_spec w valid

end PEqualNP.ResolutionCover.InternalNot

namespace PEqualNP.SparsePartite.Collision

open PEqualNP.ProofComplexity (Satisfies)
open PEqualNP.ResolutionCover
open PerfectCover (perfectCNF)
open Polytope (point weightedScore selectedCoordinates)
open BinaryWeights (DyadicUnitWeights PositiveUnitDiagonal PositiveUnitWeights
  RelativeApproximatesOn markedZeroProjection markedZeroProjection_binary)
open MonotoneReal (binary bitValue affine_shift_input_real)
open Assignment (specializeAffine specializeAffine_eval specializeAffine_nonlinearGates)
open scoped BigOperators

variable {c m h s : ℕ} {N : Fin (2*c) → Finset (Fin c)}

/-- Each interval advances by the least power of two strictly above the matching size. -/
def scalePrecision (q r : ℕ) : ℕ := (Nat.log2 q+1)*r

noncomputable def scaleEndpoint (q r j : ℕ) : ℝ :=
  ((2^scalePrecision q j : ℕ) : ℝ) / ((2^scalePrecision q r : ℕ) : ℝ)

theorem scaleEndpoint_pos (q r j : ℕ) : 0 < scaleEndpoint q r j := by
  unfold scaleEndpoint
  positivity

private theorem scaleNumerator_mono (q : ℕ) : Monotone (fun j => 2^scalePrecision q j) := by
  intro i j le
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ le)

theorem scaleEndpoint_mono (q r : ℕ) : Monotone (scaleEndpoint q r) := by
  intro i j le
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast scaleNumerator_mono q le

private theorem scale_step_bound (q : ℕ) (qPos : 0 < q) :
    q+1 ≤ 2^(Nat.log2 q+1) :=
  (Nat.log2_lt qPos.ne').mp (Nat.lt_succ_self _)

private theorem scaleNumerator_step (q j : ℕ) :
    2^scalePrecision q (j+1) = 2^scalePrecision q j * 2^(Nat.log2 q+1) := by
  simp only [scalePrecision, Nat.mul_succ, pow_add]

private theorem upper_scaleNumerator (q j : ℕ) (qPos : 0 < q) :
    (q+1)*2^scalePrecision q j ≤ 2^scalePrecision q (j+1) := by
  rw [scaleNumerator_step, mul_comm (q+1)]
  exact Nat.mul_le_mul_left _ (scale_step_bound q qPos)

/-- Ordered endpoints lie on the diagonal, with all coordinates equal. -/
noncomputable def diagonalWeights (B : PartiteMarkedBoard (pairs N m) h) (r : ℕ)
    (i : Fin (r+1)) : ↥B.board → ℝ := fun _ => scaleEndpoint B.q r i.val

/-- Encode each source bit by two weights within the interval. Every row
has the same positive offset, so the offset adds exactly one normalized unit. -/
noncomputable def intervalWeights (B : PartiteMarkedBoard (pairs N m) h) (r : ℕ)
    (j : Fin r) (x : Test N m → Bool) (t : ↥B.board) : ℝ :=
  scaleEndpoint B.q r j.val * (1+(B.q : ℝ)*compactMarkWeight B x t)

theorem diagonalWeights_mono (B : PartiteMarkedBoard (pairs N m) h) (r : ℕ) :
    Monotone (diagonalWeights B r) :=
  fun _ _ le _ => scaleEndpoint_mono B.q r le

private theorem compactMarkWeight_bits (B : PartiteMarkedBoard (pairs N m) h)
    (x : Test N m → Bool) (t : ↥B.board) :
    compactMarkWeight B x t = 0 ∨ compactMarkWeight B x t = 1 := by
  apply markedZeroProjection_binary B.mark (binary x) _ t
  intro e
  change bitValue (x e) = 0 ∨ bitValue (x e) = 1
  cases x e <;> simp [bitValue]

theorem diagonalWeights_dyadic (B : PartiteMarkedBoard (pairs N m) h) (r : ℕ) (i : Fin (r+1)) :
    DyadicUnitWeights (scalePrecision B.q r) (diagonalWeights B r i) := by
  intro t
  exact ⟨2^scalePrecision B.q i.val, Nat.two_pow_pos _,
    scaleNumerator_mono B.q (Nat.lt_succ_iff.mp i.isLt), rfl⟩

theorem diagonalWeights_positive (B : PartiteMarkedBoard (pairs N m) h) (r : ℕ) (i : Fin (r+1)) :
    PositiveUnitDiagonal (diagonalWeights B r i) := by
  refine ⟨scaleEndpoint B.q r i.val, scaleEndpoint_pos _ _ _, ?_, fun _ => rfl⟩
  exact (div_le_one (by positivity)).mpr (by
    exact_mod_cast scaleNumerator_mono B.q (Nat.lt_succ_iff.mp i.isLt))

theorem intervalWeights_dyadic (B : PartiteMarkedBoard (pairs N m) h) (r : ℕ) (j : Fin r)
    (x : Test N m → Bool) : DyadicUnitWeights (scalePrecision B.q r) (intervalWeights B r j x) := by
  intro t
  rcases compactMarkWeight_bits B x t with low | high
  · refine ⟨2^scalePrecision B.q j.val, Nat.two_pow_pos _, scaleNumerator_mono _ j.isLt.le, ?_⟩
    simp only [intervalWeights, low, mul_zero, add_zero, mul_one, scaleEndpoint]
  · refine ⟨(B.q+1)*2^scalePrecision B.q j.val, by positivity, ?_, ?_⟩
    · exact (upper_scaleNumerator B.q j.val B.qPos).trans (scaleNumerator_mono _ j.isLt)
    · simp only [intervalWeights, high, mul_one, scaleEndpoint, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      ring

theorem intervalWeights_between (B : PartiteMarkedBoard (pairs N m) h) (r : ℕ) (j : Fin r)
    (x : Test N m → Bool) :
    diagonalWeights B r j.castSucc ≤ intervalWeights B r j x ∧
      intervalWeights B r j x ≤ diagonalWeights B r j.succ := by
  have highAtMost : scaleEndpoint B.q r j.val*(1+(B.q : ℝ)) ≤ scaleEndpoint B.q r (j.val+1) := by
    unfold scaleEndpoint
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [mul_comm, add_comm 1 (B.q : ℝ)]
    exact_mod_cast upper_scaleNumerator B.q j.val B.qPos
  constructor
  · intro t
    change scaleEndpoint B.q r j.val ≤ intervalWeights B r j x t
    rcases compactMarkWeight_bits B x t with low | high
    · simp only [intervalWeights, low, mul_zero, add_zero, mul_one, le_refl]
    · simp only [intervalWeights, high, mul_one]
      have qNonneg : (0 : ℝ) ≤ B.q := Nat.cast_nonneg _
      calc
        scaleEndpoint B.q r j.val = scaleEndpoint B.q r j.val * 1 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [qNonneg]) (scaleEndpoint_pos _ _ _).le
  · intro t
    change intervalWeights B r j x t ≤ scaleEndpoint B.q r (j.val+1)
    rcases compactMarkWeight_bits B x t with low | high
    · simpa only [intervalWeights, low, mul_zero, add_zero, mul_one] using
        scaleEndpoint_mono B.q r (Nat.le_succ j.val)
    · simpa only [intervalWeights, high, mul_one] using highAtMost

/-- A feasible source solution gains all marked mass, while each missing
test decreases the score by the same positive amount at every scale. -/
theorem intervalWeight_score (B : PartiteMarkedBoard (pairs N m) h) (r : ℕ) (j : Fin r)
    (x : Test N m → Bool) (b : ↥B.board → Bool) (valid : Satisfies b (perfectCNF B.board))
    (choice : Fin (2*c) → Fin m) (reads : ∀ e, b (B.mark e) = fill (pairs N m) choice (signal e)) :
    weightedScore (intervalWeights B r j x) (point b) =
      (scaleEndpoint B.q r j.val*(B.q : ℝ))*
        (1+(collisionPairCount N : ℝ)-(lostTests (pairs N m) x choice).card) := by
  have selected : (selectedCoordinates b).card = B.q :=
    (card_selected_eq_of_perfect B.board b valid).trans (B.balanced 0)
  have baseMass : (∑ t, point b t) = (B.q : ℝ) := by
    rw [← selected]
    unfold point selectedCoordinates
    rw [← Finset.sum_filter]
    simp
  have marked : weightedScore (compactMarkWeight B x) (point b) =
      (collisionPairCount N : ℝ)-(lostTests (pairs N m) x choice).card :=
    zero_projected_partite_score N m B x b choice reads
  simp only [intervalWeights, weightedScore, mul_assoc, add_mul, one_mul, ← Finset.mul_sum,
    Finset.sum_add_distrib, baseMass] at marked ⊢
  rw [marked]
  ring

private theorem projected_intervalWeight (B : PartiteMarkedBoard (pairs N m) h)
    (r : ℕ) (j : Fin r) (x : Test N m → Bool) (t : ↥B.board) :
    let scale := scaleEndpoint B.q r j.val
    (Sum.map (fun _ => scale) id (markedZeroProjection B.mark t)).elim id
        (fun e => scale+(scale*(B.q : ℝ))*binary x e) = intervalWeights B r j x t := by
  unfold intervalWeights compactMarkWeight markedZeroProjection
  cases BinaryWeights.markedOneProjection B.mark t with
  | inl fixed => simp only [Sum.map_inl, Sum.elim_inl, id_eq, mul_zero, add_zero, mul_one]
  | inr e => simp only [Sum.map_inr, Sum.elim_inr, id_eq]; ring

/-- All intervals contain the same colored separation problem. Freezing
the complements changes neither the board nor the counted gate budget. -/
theorem diagonal_scale_separator (B : PartiteMarkedBoard (pairs N m) h) (r : ℕ)
    (C : InternalNot.Circuit ↥B.board s) (rangeDomain accuracyDomain : (↥B.board → ℝ) → Prop)
    (endpointLegal : ∀ j, rangeDomain (diagonalWeights B r j))
    (sampleLegal : ∀ j x, accuracyDomain (intervalWeights B r j x))
    (budget : C.IntervalBudget rangeDomain r)
    (cPos : 0 < c) (few : collisionPairCount N ≤ 64*c)
    (approx : RelativeApproximatesOn B.board accuracyDomain
      (fun w => InternalNot.eval C w C.output) (1/200)) :
    let u := Fintype.card (Test N m)
    RealColorSeparates (pairs N m) c (ScaledMaxPlus.compressionBudget u C.nonlinearGates.card+2*u+2) := by
  obtain ⟨j,D,dCount,dOutput,pinned⟩ := InternalNot.exists_pinned_legal_box C rangeDomain budget
    (diagonalWeights B r) (diagonalWeights_mono B r) endpointLegal
  let scale := scaleEndpoint B.q r j.val
  let α := scale*(B.q : ℝ)
  have alphaPos : 0 < α := mul_pos (scaleEndpoint_pos _ _ _) (by exact_mod_cast B.qPos)
  let σ := fun t => Sum.map (fun _ => scale) id (markedZeroProjection B.mark t)
  let D' := specializeAffine D σ
  obtain ⟨t,E,size,same⟩ := AffineMonotone.compress_to_monotone_real D'
  have size' : t ≤ ScaledMaxPlus.compressionBudget (Fintype.card (Test N m)) C.nonlinearGates.card := by
    simpa only [D', specializeAffine_nonlinearGates, dCount] using size
  obtain ⟨v,R,extra,shift⟩ := affine_shift_input_real E scale α alphaPos.le
  have value (x : Test N m → Bool) :
      R.eval (binary x) R.output = InternalNot.eval C (intervalWeights B r j x) C.output := by
    obtain ⟨below,above⟩ := intervalWeights_between B r j x
    rw [shift, same]
    have proj := specializeAffine_eval D σ (fun e => scale+α*binary x e) D.output
    change AffineMonotone.eval D' (fun e => scale+α*binary x e) D.output = _ at proj
    change AffineMonotone.eval D' (fun e => scale+α*binary x e) D.output = _
    rw [proj]
    have inputs : (fun t => (σ t).elim id (fun e => scale+α*binary x e)) = intervalWeights B r j x :=
      funext (projected_intervalWeight B r j x)
    rw [inputs, ← dOutput]
    exact pinned _ below above D.output
  let mass : ℝ := 1+(collisionPairCount N : ℝ)
  let η : ℝ := 1/200
  let high := (1-η)*(α*mass)
  let low := (1+η)*(α*(mass-(c : ℝ)))
  have positiveC : (0 : ℝ) < c := by exact_mod_cast cPos
  have one : (1 : ℝ) ≤ c := by exact_mod_cast cPos
  have pairBound : (collisionPairCount N : ℝ) ≤ 64*(c : ℝ) := by exact_mod_cast few
  have normalizedGap : 2*η*mass < (c : ℝ) := by
    dsimp only [η, mass]
    linarith only [pairBound, one]
  have etaPos : 0 ≤ η := by norm_num [η]
  have margins : low < high := by
    have scaledGap := mul_lt_mul_of_pos_left normalizedGap alphaPos
    have slack : 0 ≤ η*(α*(c : ℝ)) := mul_nonneg etaPos (mul_nonneg alphaPos.le positiveC.le)
    dsimp only [low, high]
    nlinarith only [scaledGap, slack]
  let θ := (low+high)/2
  refine ⟨v+1, R.withThreshold θ, by omega, ?_, ?_⟩
  · intro x feasible
    obtain ⟨choice,zero⟩ := feasible_lostTests_zero (pairs N m) x feasible
    obtain ⟨b,valid,reads⟩ := B.lifts choice
    have bound := (approx _ (sampleLegal j x)).1 b valid
    rw [intervalWeight_score B r j x b valid choice reads, zero, Nat.cast_zero, sub_zero] at bound
    have accepts : θ ≤ R.eval (binary x) R.output := by
      rw [value x]
      exact (show θ ≤ high by dsimp only [θ]; linarith only [margins]).trans bound
    simp only [MonotoneReal.eval_withThreshold, MonotoneReal.threshold, ite_eq_left accepts]
  · intro x colored
    obtain ⟨b,valid,bound⟩ := (approx _ (sampleLegal j x)).2
    obtain ⟨choice,reads⟩ := B.reads b valid
    rw [intervalWeight_score B r j x b valid choice reads] at bound
    have loss := color_lostTests_lower (pairs N m) x choice colored cPos
    rw [balanced_color_deficit cPos] at loss
    have valueBound : InternalNot.eval C (intervalWeights B r j x) C.output ≤ low := by
      refine bound.trans (mul_le_mul_of_nonneg_left ?_ (by linarith only [etaPos]))
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left loss mass) alphaPos.le
    have rejects : R.eval (binary x) R.output < θ := by
      rw [value x]
      exact valueBound.trans_lt (show low < θ by dsimp only [θ]; linarith only [margins])
    simp only [MonotoneReal.eval_withThreshold, MonotoneReal.threshold, ite_eq_right (not_le_of_gt rejects)]

end PEqualNP.SparsePartite.Collision

namespace PEqualNP.SparsePartite.Collision

open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfiable)
open PEqualNP.ResolutionCover
open PerfectCover (Triple perfectCNF)
open BinaryWeights (DyadicUnitWeights PositiveUnitDiagonal PositiveUnitWeights RelativeApproximatesOn)

variable {c : ℕ}

/-- One balanced board works for every finite interval budget. Its size,
degree and girth depend only on the source list-coloring problem. -/
theorem diagonal_scale_family (N : Fin (2*c) → Finset (Fin c)) (m h L : ℕ)
    (cPos : 0 < c) (mPos : 0 < m) (hTwo : 2 ≤ h)
    (few : collisionPairCount N ≤ 64*c) (lower : ListLower N m L) :
    let u := collisionPairCount N*m*m
    ∃ (B : Finset Triple) (q : ℕ),
      4*c*m+2*c+u ≤ B.card ∧ B.card ≤ 294*2^h*(22*c*m+6*c+8*u) ∧
      NoShort h B ∧ (∀ i v, (degreeFiber B i v).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
      0 < q ∧ q ≤ B.card ∧ (∀ i : Fin 3, (B.image (fun t => t i)).card = q) ∧
      (∀ (r s : ℕ) (C : InternalNot.Circuit ↥B s),
        C.IntervalBudget (DyadicUnitWeights (scalePrecision q r)) r →
        RelativeApproximatesOn B (DyadicUnitWeights (scalePrecision q r))
          (fun w => InternalNot.eval C w C.output) (1/200) →
        L ≤ ScaledMaxPlus.compressionBudget u C.nonlinearGates.card+2*u+2) ∧
      ∀ (s : ℕ) (C : InternalNot.Circuit ↥B s),
        C.FiniteNotRangeOn PositiveUnitDiagonal →
        RelativeApproximatesOn B PositiveUnitWeights (fun w => InternalNot.eval C w C.output) (1/200) →
        L ≤ ScaledMaxPlus.compressionBudget u C.nonlinearGates.card+2*u+2 := by
  obtain ⟨B⟩ := sparse_partite_marked_board (pairs N m) (by omega) mPos h hTwo
  have source := list_lower_of_color_separator N m L lower
  have qLe : B.q ≤ B.board.card := by rw [← B.balanced 0]; exact Finset.card_image_le
  refine ⟨B.board,B.q,?_,?_,B.girth,B.degree,B.satisfiable,B.qPos,qLe,B.balanced,?_,?_⟩
  · simpa only [card_test, ← Nat.mul_assoc] using B.lower
  · simpa only [card_test, ← Nat.mul_assoc] using B.size
  · intro r s C budget approx
    have result := source _ (diagonal_scale_separator B r C
      (DyadicUnitWeights (scalePrecision B.q r)) (DyadicUnitWeights (scalePrecision B.q r))
      (diagonalWeights_dyadic B r) (intervalWeights_dyadic B r) budget cPos few approx)
    simpa only [card_test] using result
  · intro s C finite approx
    obtain ⟨r,budget⟩ := InternalNot.exists_interval_budget_of_finite_range C PositiveUnitDiagonal finite
    have result := source _ (diagonal_scale_separator B r C PositiveUnitDiagonal PositiveUnitWeights
      (diagonalWeights_positive B r) (fun j x => (intervalWeights_dyadic B r j x).positiveUnit)
      budget cPos few approx)
    simpa only [card_test] using result

end PEqualNP.SparsePartite.Collision
