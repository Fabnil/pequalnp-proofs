import RoundedMonotoneAssignment

/-!
# Relative rounding of deficits in monotone max-plus circuits

Measure each signal by its deficit from the all-one evaluation. Affine gates
then have zero bias, and a maximum becomes a minimum with nonnegative shifts,
one of which is zero. The counted gate set is unchanged.

Nonnegative affine cuts and positive subhomogeneous gates preserve a common
relative error factor. On a geometric grid with a spare margin above zero,
rounding both operands and the answer at a counted gate loses two factors of
the grid ratio. Thus the error factor depends on the counted gates alone.
The binary assignment promise is preserved when the perfect-case deficit
bound times this factor is strictly below the capped-case deficit bound.
-/

namespace PEqualNP.ResolutionCover.AffineMonotone

open scoped BigOperators

variable {V : Type} {s : Nat}

/-- Every nonlinear gate applies the ordinary binary maximum. -/
def MaxOnly (C : Circuit V s) : Prop :=
  ∀ (g : Fin s) (f : ℝ × ℝ → ℝ) (mono : Monotone f) (l r : Fin g.val),
    C.gates g = .nonlinear f mono l r → ∀ z, f z = max z.1 z.2

noncomputable def baseline (C : Circuit V s) (g : Fin s) : ℝ :=
  eval C (fun _ => 1) g

noncomputable def deficitSlack (C : Circuit V s) (g : Fin s) (p : Fin g.val) : ℝ :=
  baseline C g - baseline C (child g p)

noncomputable def minPlus (a b : ℝ) (z : ℝ × ℝ) : ℝ :=
  min (z.1 + a) (z.2 + b)

theorem monotone_minPlus (a b : ℝ) : Monotone (minPlus a b) := by
  intro z z' le
  exact min_le_min (add_le_add le.1 le_rfl) (add_le_add le.2 le_rfl)

/-- Convert a max-only circuit to deficits from the all-one evaluation, keeping
the gate order, affine coefficients, and nonlinear operands. -/
noncomputable def Circuit.deficit (C : Circuit V s) : Circuit V s where
  gates g := match C.gates g with
    | .input i => .input i
    | .affine _ weight nonneg => .affine 0 weight nonneg
    | .nonlinear _ _ l r =>
      .nonlinear (minPlus (deficitSlack C g l) (deficitSlack C g r)) (monotone_minPlus _ _) l r
  output := C.output

theorem deficit_nonlinearGates (C : Circuit V s) :
    C.deficit.nonlinearGates = C.nonlinearGates := by
  ext g
  simp only [Circuit.mem_nonlinearGates]
  unfold Circuit.isNonlinear
  cases gate : C.gates g <;> simp [Circuit.deficit, gate]

theorem deficit_cutBias_zero (C : Circuit V s) (g : Fin s) : cutBias C.deficit g = 0 := by
  rw [cutBias]
  cases gate : C.gates g with
  | input i => simp [Circuit.deficit, gate]
  | affine bias weight nonneg =>
    have shape : C.deficit.gates g = .affine 0 weight nonneg := by simp [Circuit.deficit, gate]
    rw [shape]
    change 0 + (∑ p : Fin g.val, weight p * cutBias C.deficit (child g p)) = 0
    rw [zero_add]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [deficit_cutBias_zero C (child g p), mul_zero]
  | nonlinear f mono l r => simp [Circuit.deficit, gate]
termination_by g.val
decreasing_by exact child_lt _ _

theorem eval_deficit_step (C : Circuit V s) (w : V → ℝ) (g : Fin s) :
    eval C.deficit w g = match C.gates g with
      | .input i => w i
      | .affine _ weight _ => ∑ p : Fin g.val, weight p * eval C.deficit w (child g p)
      | .nonlinear _ _ l r => minPlus (deficitSlack C g l) (deficitSlack C g r)
          (eval C.deficit w (child g l), eval C.deficit w (child g r)) := by
  rw [eval]
  cases gate : C.gates g <;> simp [Circuit.deficit, gate]

theorem eval_max_of_gate (C : Circuit V s) (maxOnly : MaxOnly C) (w : V → ℝ) (g : Fin s)
    {f : ℝ × ℝ → ℝ} {mono : Monotone f} {l r : Fin g.val}
    (gate : C.gates g = .nonlinear f mono l r) :
    eval C w g = max (eval C w (child g l)) (eval C w (child g r)) := by
  rw [eval, gate]
  exact maxOnly g f mono l r gate _

theorem nonlinear_slacks (C : Circuit V s) (maxOnly : MaxOnly C) (g : Fin s)
    {f : ℝ × ℝ → ℝ} {mono : Monotone f} {l r : Fin g.val}
    (gate : C.gates g = .nonlinear f mono l r) :
    0 ≤ deficitSlack C g l ∧ 0 ≤ deficitSlack C g r ∧
      min (deficitSlack C g l) (deficitSlack C g r) = 0 := by
  have base : baseline C g = max (baseline C (child g l)) (baseline C (child g r)) :=
    eval_max_of_gate C maxOnly (fun _ => 1) g gate
  unfold deficitSlack
  rw [base]
  refine ⟨sub_nonneg.mpr (le_max_left _ _), sub_nonneg.mpr (le_max_right _ _), ?_⟩
  rcases le_total (baseline C (child g l)) (baseline C (child g r)) with le | le
  · rw [max_eq_right le, sub_self, min_eq_right (sub_nonneg.mpr le)]
  · rw [max_eq_left le, sub_self, min_eq_left (sub_nonneg.mpr le)]

theorem deficit_nonlinear_shape (C : Circuit V s) (maxOnly : MaxOnly C) (g : Fin s)
    {f : ℝ × ℝ → ℝ} {mono : Monotone f} {l r : Fin g.val}
    (gate : C.deficit.gates g = .nonlinear f mono l r) :
    f = minPlus (deficitSlack C g l) (deficitSlack C g r) ∧
      0 ≤ deficitSlack C g l ∧ 0 ≤ deficitSlack C g r ∧
        min (deficitSlack C g l) (deficitSlack C g r) = 0 := by
  cases original : C.gates g with
  | input i => simp [Circuit.deficit, original] at gate
  | affine bias weight nonneg => simp [Circuit.deficit, original] at gate
  | nonlinear f' mono' l' r' =>
    have shape : Gate.nonlinear (V := V) (minPlus (deficitSlack C g l') (deficitSlack C g r'))
        (monotone_minPlus _ _) l' r' = Gate.nonlinear f mono l r := by
      simpa only [Circuit.deficit, original] using gate
    obtain ⟨same, sameL, sameR⟩ := Gate.nonlinear.inj shape
    subst l
    subst r
    exact ⟨same.symm, nonlinear_slacks C maxOnly g original⟩

private theorem sub_max_eq_min (c a b : ℝ) : c - max a b = min (c-a) (c-b) := by
  rcases le_total a b with le | le
  · rw [max_eq_right le, min_eq_right (sub_le_sub_left le c)]
  · rw [max_eq_left le, min_eq_left (sub_le_sub_left le c)]

/-- The deficit circuit computes each original wire's exact drop from its all-one value. -/
theorem eval_deficit (C : Circuit V s) (maxOnly : MaxOnly C) (x : V → ℝ) (g : Fin s) :
    eval C.deficit (fun i => 1-x i) g = baseline C g - eval C x g := by
  rw [eval_deficit_step]
  cases gate : C.gates g with
  | input i =>
    have base : baseline C g = 1 := by rw [baseline, eval, gate]
    have value : eval C x g = x i := by rw [eval, gate]
    rw [base, value]
  | affine bias weight nonneg =>
    have original (w : V → ℝ) :
        eval C w g = bias + ∑ p : Fin g.val, weight p * eval C w (child g p) := by
      rw [eval, gate]
    have base : baseline C g = bias + ∑ p : Fin g.val, weight p * baseline C (child g p) :=
      original (fun _ => 1)
    have inner (p : Fin g.val) := eval_deficit C maxOnly x (child g p)
    rw [base, original x]
    simp only [inner, mul_sub, Finset.sum_sub_distrib]
    ring
  | nonlinear f mono l r =>
    have left := eval_deficit C maxOnly x (child g l)
    have right := eval_deficit C maxOnly x (child g r)
    change minPlus (deficitSlack C g l) (deficitSlack C g r)
      (eval C.deficit (fun i => 1-x i) (child g l),
       eval C.deficit (fun i => 1-x i) (child g r)) = _
    rw [eval_max_of_gate C maxOnly x g gate, sub_max_eq_min, left, right]
    simp only [minPlus, deficitSlack]
    congr 1 <;> ring
termination_by g.val
decreasing_by all_goals exact child_lt _ _

theorem eval_deficit_zero (C : Circuit V s) (maxOnly : MaxOnly C) (g : Fin s) :
    eval C.deficit (fun _ => 0) g = 0 := by
  simpa only [baseline, sub_self] using eval_deficit C maxOnly (fun _ => 1) g

end PEqualNP.ResolutionCover.AffineMonotone

namespace PEqualNP.ResolutionCover.LevelCircuits

variable {m : ℕ}

private theorem roundDown_bounds (A : Alphabet (m + 1)) (zero : A.value 0 = 0) (y : ℝ)
    (nonnegative : 0 ≤ y) : 0 ≤ A.roundDown y ∧ A.roundDown y ≤ y := by
  have floor_nonneg : 0 ≤ A.roundDown y := by
    simpa only [zero, Alphabet.roundDown] using A.strict.monotone (Fin.zero_le (A.floorRank y))
  have allowed := (level_le_roundDown_iff A y (A.floorRank y)).mp le_rfl
  refine ⟨floor_nonneg, ?_⟩
  rcases allowed with first | below
  · simpa only [Alphabet.roundDown, first, zero] using nonnegative
  · exact below

/-- On a geometric mesh, rounding down on the positive interval loses at
most one ratio step. The zero input is represented exactly. -/
theorem relative_roundDown (A : Alphabet (m + 1)) (R : ℝ) (ratio : 1 ≤ R)
    (zero : A.value 0 = 0)
    (spacing : ∀ j : Fin (m + 1), 0 < j.val → A.value j.succ ≤ R * A.value j.castSucc)
    (y : ℝ) (upper : y ≤ A.value (Fin.last (m + 1)))
    (range : y = 0 ∨ A.value (0 : Fin (m + 1)).succ ≤ y) :
    0 ≤ A.roundDown y ∧ A.roundDown y ≤ y ∧ y ≤ R * A.roundDown y := by
  let p : Fin ((m + 1) + 1) := (0 : Fin (m + 1)).succ
  have p_nonneg : 0 ≤ A.value p := by
    simpa only [zero] using A.strict.monotone (Fin.zero_le p)
  have y_nonneg : 0 ≤ y := by
    rcases range with eq | lower
    · simp [eq]
    · exact p_nonneg.trans lower
  obtain ⟨floor_nonneg, floor_le⟩ := roundDown_bounds A zero y y_nonneg
  refine ⟨floor_nonneg, floor_le, ?_⟩
  rcases range with eq | lower
  · exact eq.le.trans (mul_nonneg (zero_le_one.trans ratio) floor_nonneg)
  by_cases last : A.floorRank y = Fin.last (m + 1)
  · have y_le_floor : y ≤ A.roundDown y := by
      simpa only [Alphabet.roundDown, last] using upper
    exact y_le_floor.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right ratio floor_nonneg)
  let j : Fin (m + 1) := ⟨(A.floorRank y).val, Fin.val_lt_last last⟩
  have base : j.castSucc = A.floorRank y := Fin.ext rfl
  have p_le : p ≤ A.floorRank y := by
    have le_value : A.value p ≤ A.value (A.floorRank y) :=
      (level_le_roundDown_iff A y p).mpr (Or.inr lower)
    exact A.strict.le_iff_le.mp le_value
  have j_pos : 0 < j.val :=
    (show 0 < p.val from Nat.zero_lt_succ _).trans_le (show p.val ≤ j.val from p_le)
  have below_next : y < A.value j.succ := by
    apply lt_of_not_ge
    intro next_allowed
    have le_value : A.value j.succ ≤ A.value (A.floorRank y) :=
      (level_le_roundDown_iff A y j.succ).mpr (Or.inr next_allowed)
    have le_rank := A.strict.le_iff_le.mp le_value
    rw [← base] at le_rank
    exact (not_le_of_gt (Fin.castSucc_lt_succ (i := j))) le_rank
  have step := spacing j j_pos
  rw [base] at step
  exact below_next.le.trans step

/-- Dropping a value below the first positive level incurs at most that
level as an additional additive error. -/
theorem relative_roundDown_with_floor (A : Alphabet (m + 1)) (R : ℝ) (ratio : 1 ≤ R)
    (zero : A.value 0 = 0)
    (spacing : ∀ j : Fin (m + 1), 0 < j.val → A.value j.succ ≤ R * A.value j.castSucc)
    (y : ℝ) (upper : y ≤ A.value (Fin.last (m + 1))) (nonnegative : 0 ≤ y) :
    0 ≤ A.roundDown y ∧ A.roundDown y ≤ y ∧
      y ≤ R * A.roundDown y + A.value (0 : Fin (m + 1)).succ := by
  let p : Fin ((m + 1) + 1) := (0 : Fin (m + 1)).succ
  have floor_bounds := roundDown_bounds A zero y nonnegative
  refine ⟨floor_bounds.1, floor_bounds.2, ?_⟩
  change y ≤ R * A.roundDown y + A.value p
  by_cases first : A.value p ≤ y
  · have p_nonneg : 0 ≤ A.value p := by
      simpa only [zero] using A.strict.monotone (Fin.zero_le p)
    have step := (relative_roundDown A R ratio zero spacing y upper (Or.inr first)).2.2
    exact step.trans (le_add_of_nonneg_right p_nonneg)
  · have gain_nonneg := mul_nonneg (zero_le_one.trans ratio) floor_bounds.1
    exact (le_of_not_ge first).trans (le_add_of_nonneg_left gain_nonneg)

end PEqualNP.ResolutionCover.LevelCircuits

namespace PEqualNP.ResolutionCover.LevelCircuits

open scoped BigOperators

variable {V : Type} {s m : ℕ}

/-- A rounded nonnegative signal underestimates the exact one by at most a factor. -/
def RelativeBound (factor rounded exactValue : ℝ) : Prop :=
  0 ≤ rounded ∧ rounded ≤ exactValue ∧ exactValue ≤ factor * rounded

theorem RelativeBound.weaken {p q u v : ℝ} (h : RelativeBound p u v) (le : p ≤ q) :
    RelativeBound q u v :=
  ⟨h.1, h.2.1, h.2.2.trans (mul_le_mul_of_nonneg_right le h.1)⟩

private theorem RelativeBound.weight {p u v c : ℝ} (h : RelativeBound p u v) (hc : 0 ≤ c) :
    RelativeBound p (c * u) (c * v) := by
  refine ⟨mul_nonneg hc h.1, mul_le_mul_of_nonneg_left h.2.1 hc, ?_⟩
  calc
    c * v ≤ c * (p * u) := mul_le_mul_of_nonneg_left h.2.2 hc
    _ = _ := by ring

/-- Nonnegative affine forms preserve a common factor. Later coordinates may
be arbitrary because their coefficients in the cut are zero. -/
theorem affine_cut_relative [Fintype V] (C : AffineMonotone.Circuit V s) (A : Alphabet m)
    (u : Fin s) (x : V → Bool) (z : Bits V C.nonlinearGates m → Bool)
    (p : ℝ) (factor : 1 ≤ p) (offset : 0 ≤ AffineMonotone.cutBias C u)
    (raw : ∀ v, z (.inl v) = x v)
    (earlier : ∀ h : ↥C.nonlinearGates, h.val.val ≤ u.val →
      RelativeBound p (decodeInputs C A z (.inr h))
        (AffineMonotone.eval C (MonotoneReal.binary x) h.val)) :
    RelativeBound p (cutValue C A u z) (AffineMonotone.eval C (MonotoneReal.binary x) u) := by
  let ideal : AffineMonotone.CutInputs C → ℝ :=
    Sum.elim (MonotoneReal.binary x) (fun h => AffineMonotone.eval C (MonotoneReal.binary x) h.val)
  have exactCut := AffineMonotone.cutAffine_eq_of_known C u (MonotoneReal.binary x) ideal
    (fun _ => rfl) (fun _ _ => rfl)
  have coord (b : AffineMonotone.CutInputs C) :
      RelativeBound p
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
      have bound : RelativeBound p (ideal (.inl v)) (ideal (.inl v)) :=
        ⟨nonneg, le_rfl, by simpa only [one_mul] using mul_le_mul_of_nonneg_right factor nonneg⟩
      exact bound.weight positive
    | inr h =>
      by_cases seen : h.val.val ≤ u.val
      · exact (earlier h seen).weight positive
      · have zero := AffineMonotone.cutCoeff_zero_of_later C u h (Nat.lt_of_not_ge seen)
        simp [zero, RelativeBound]
  rw [cutValue, ← exactCut]
  refine ⟨add_nonneg offset (Finset.sum_nonneg fun b _ => (coord b).1),
    add_le_add le_rfl (Finset.sum_le_sum fun b _ => (coord b).2.1), ?_⟩
  calc
    _ ≤ p * AffineMonotone.cutBias C u +
        ∑ b, p * (AffineMonotone.cutCoeff C u b * decodeInputs C A z b) :=
      add_le_add (by simpa only [one_mul] using mul_le_mul_of_nonneg_right factor offset)
        (Finset.sum_le_sum fun b _ => (coord b).2.2)
    _ = _ := by rw [mul_add, Finset.mul_sum]

/-- A positive binary operation is subhomogeneous on the nonnegative quadrant. -/
structure PositiveScale (f : ℝ × ℝ → ℝ) : Prop where
  atZero : 0 ≤ f (0, 0)
  scale : ∀ (p u v : ℝ), 1 ≤ p → 0 ≤ u → 0 ≤ v →
    f (p * u, p * v) ≤ p * f (u, v)

theorem PositiveScale.propagate {f : ℝ × ℝ → ℝ} (hf : PositiveScale f)
    (mono : Monotone f) {p : ℝ} (factor : 1 ≤ p) {u v x y : ℝ}
    (left : RelativeBound p u x) (right : RelativeBound p v y) :
    RelativeBound p (f (u, v)) (f (x, y)) := by
  refine ⟨hf.atZero.trans (mono ⟨left.1, right.1⟩), mono ⟨left.2.1, right.2.1⟩, ?_⟩
  exact (mono ⟨left.2.2, right.2.2⟩).trans (hf.scale p u v factor left.1 right.1)

end PEqualNP.ResolutionCover.LevelCircuits

namespace PEqualNP.ResolutionCover.LevelCircuits

variable {V : Type} {s m : ℕ}

/-- An exact signal is either zero or remains above the first positive grid
level even after division by the full error factor. -/
def GridFit (A : Alphabet (m+1)) (p y : ℝ) : Prop :=
  y ≤ A.value (Fin.last (m+1)) ∧ (y = 0 ∨ p * A.value (0 : Fin (m+1)).succ ≤ y)

structure RelativeCertificate (C : AffineMonotone.Circuit V s) (A : Alphabet (m+1))
    (R : ℝ) : Prop where
  factor : 1 ≤ R
  zero : A.value 0 = 0
  spacing : ∀ j : Fin (m+1), 0 < j.val → A.value j.succ ≤ R * A.value j.castSucc
  offset : ∀ u, 0 ≤ AffineMonotone.cutBias C u
  positive : ∀ (g : ↥C.nonlinearGates) (f : ℝ × ℝ → ℝ) (mono : Monotone f)
    (l r : Fin g.val.val), C.gates g.val = .nonlinear f mono l r → PositiveScale f
  ranges : ∀ (x : V → Bool) (g : ↥C.nonlinearGates) (f : ℝ × ℝ → ℝ) (mono : Monotone f)
    (l r : Fin g.val.val), C.gates g.val = .nonlinear f mono l r →
    GridFit A (R^(2*C.nonlinearGates.card))
      (AffineMonotone.eval C (MonotoneReal.binary x) (AffineMonotone.child g.val l)) ∧
    GridFit A (R^(2*C.nonlinearGates.card))
      (AffineMonotone.eval C (MonotoneReal.binary x) (AffineMonotone.child g.val r)) ∧
    GridFit A (R^(2*C.nonlinearGates.card))
      (AffineMonotone.eval C (MonotoneReal.binary x) g.val)

private theorem round_relative_bound (A : Alphabet (m+1)) {R p full u v : ℝ}
    (ratio : 1 ≤ R) (zero : A.value 0 = 0)
    (spacing : ∀ j : Fin (m+1), 0 < j.val → A.value j.succ ≤ R * A.value j.castSucc)
    (factor : 1 ≤ p) (withinFactor : p ≤ full) (exactRange : GridFit A full v)
    (bound : RelativeBound p u v) : RelativeBound (p*R) (A.roundDown u) v := by
  have factorPos := zero_lt_one.trans_le factor
  have firstNonneg : 0 ≤ A.value (0 : Fin (m+1)).succ := by
    rw [← zero]
    exact A.strict.monotone (Fin.zero_le _)
  have range : u = 0 ∨ A.value (0 : Fin (m+1)).succ ≤ u := by
    rcases exactRange.2 with same | above
    · exact Or.inl (le_antisymm (bound.2.1.trans (le_of_eq same)) bound.1)
    · right
      have scaled : p * A.value (0 : Fin (m+1)).succ ≤ p * u :=
        (mul_le_mul_of_nonneg_right withinFactor firstNonneg).trans (above.trans bound.2.2)
      exact le_of_not_gt fun below => (not_lt_of_ge scaled) (mul_lt_mul_of_pos_left below factorPos)
  obtain ⟨nonneg, lower, upper⟩ := relative_roundDown A R ratio zero spacing u
    (bound.2.1.trans exactRange.1) range
  refine ⟨nonneg, lower.trans bound.2.1, ?_⟩
  calc
    v ≤ p * u := bound.2.2
    _ ≤ p * (R * A.roundDown u) := mul_le_mul_of_nonneg_left upper factorPos.le
    _ = _ := (mul_assoc _ _ _).symm

private theorem relative_rank_le_card (C : AffineMonotone.Circuit V s)
    (h : ↥C.nonlinearGates) (S : Finset (Fin s)) (contains : h.val ∈ S)
    (included : C.nonlinearGates.filter (fun i => i.val < h.val.val) ⊆ S) :
    nonlinearRank C h.val + 1 ≤ S.card := by
  let earlier := C.nonlinearGates.filter (fun i => i.val < h.val.val)
  have absent : h.val ∉ earlier := by simp [earlier]
  have sub : insert h.val earlier ⊆ S := Finset.insert_subset_iff.mpr ⟨contains, included⟩
  have card := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem absent] at card
  exact card

private theorem relative_rank_lt (C : AffineMonotone.Circuit V s) (h : ↥C.nonlinearGates)
    (g : Fin s) (earlier : h.val.val < g.val) :
    nonlinearRank C h.val + 1 ≤ nonlinearRank C g := by
  change nonlinearRank C h.val + 1 ≤ (C.nonlinearGates.filter (fun i => i.val < g.val)).card
  refine relative_rank_le_card C h _ (Finset.mem_filter.mpr ⟨h.property, earlier⟩) ?_
  intro j hj
  obtain ⟨present, below⟩ := Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr ⟨present, below.trans earlier⟩

private theorem relative_gate_shape (C : AffineMonotone.Circuit V s) (g : ↥C.nonlinearGates) :
    ∃ (f : ℝ × ℝ → ℝ) (mono : Monotone f) (l r : Fin g.val.val),
      C.gates g.val = .nonlinear f mono l r := by
  have nonlinear := (C.mem_nonlinearGates g.val).mp g.property
  cases gate : C.gates g.val with
  | input i => simp [AffineMonotone.Circuit.isNonlinear, gate] at nonlinear
  | affine bias weight nonneg => simp [AffineMonotone.Circuit.isNonlinear, gate] at nonlinear
  | nonlinear f mono l r => exact ⟨f, mono, l, r, rfl⟩

/-- Relative rounding loses at most two factors of R per counted gate.
Affine cuts preserve the factor regardless of the size of their coefficients. -/
theorem relative_compilation [Fintype V] (C : AffineMonotone.Circuit V s) (A : Alphabet (m+1))
    (θ R : ℝ) (certificate : RelativeCertificate C A R) (x : V → Bool) :
    RelativeBound (R^(2*C.nonlinearGates.card)) (roundedValue C A θ x)
      (AffineMonotone.eval C (MonotoneReal.binary x) C.output) := by
  let P := roundedCompile C A θ
  let ideal := AffineMonotone.eval C (MonotoneReal.binary x)
  have factorRank (k : ℕ) : 1 ≤ R^k := one_le_pow₀ certificate.factor
  have factorOrder {j k : ℕ} (le : j ≤ k) : R^j ≤ R^k :=
    pow_le_pow_right₀ certificate.factor le
  have rankCap (g : ↥C.nonlinearGates) : nonlinearRank C g.val + 1 ≤ C.nonlinearGates.card :=
    relative_rank_le_card C g _ g.property (Finset.filter_subset _ _)
  have localBound : ∀ g : ↥C.nonlinearGates,
      RelativeBound (R^(2*(nonlinearRank C g.val+1)))
        (decodeInputs C A (P.finalBits x) (.inr g)) (ideal g.val) := by
    suffices ∀ k : ℕ, ∀ g : ↥C.nonlinearGates, g.val.val = k →
        RelativeBound (R^(2*(nonlinearRank C g.val+1)))
          (decodeInputs C A (P.finalBits x) (.inr g)) (ideal g.val) by
      exact fun g => this g.val.val g rfl
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro g index
      obtain ⟨f, mono, l, r, gate⟩ := relative_gate_shape C g
      let z := P.priorBits x g
      let rank := nonlinearRank C g.val
      let p := R^(2*rank)
      have nextCap : rank + 1 ≤ C.nonlinearGates.card := rankCap g
      have oneStep : 1 ≤ p*R := by
        change 1 ≤ R^(2*rank)*R
        rw [← pow_succ]
        exact factorRank _
      have beforeCap : p ≤ R^(2*C.nonlinearGates.card) := factorOrder (by omega)
      have afterCap : p*R ≤ R^(2*C.nonlinearGates.card) := by
        change R^(2*rank)*R ≤ _
        rw [← pow_succ]
        exact factorOrder (by omega)
      have operand (i : Fin g.val.val) :
          RelativeBound p (cutValue C A (AffineMonotone.child g.val i) z)
            (ideal (AffineMonotone.child g.val i)) := by
        refine affine_cut_relative C A _ x z p (factorRank _) (certificate.offset _) (fun _ => rfl) ?_
        intro h seen
        have earlier := seen.trans_lt (AffineMonotone.child_lt g.val i)
        have decodePrior : decodeInputs C A z (.inr h) = decodeInputs C A (P.finalBits x) (.inr h) := by
          simp only [decodeInputs, z, Program.priorBits_inr, ite_eq_left earlier, Program.finalBits_inr]
        rw [decodePrior]
        have rankLe : nonlinearRank C h.val + 1 ≤ rank := relative_rank_lt C h g.val earlier
        exact (ih h.val.val (index ▸ earlier) h rfl).weaken (factorOrder (by omega))
      have actual : ideal g.val =
          f (ideal (AffineMonotone.child g.val l), ideal (AffineMonotone.child g.val r)) := by
        dsimp only [ideal]
        rw [AffineMonotone.eval, gate]
      obtain ⟨left, right, result⟩ := certificate.ranges x g f mono l r gate
      have roundOperand (i : Fin g.val.val)
          (range : GridFit A (R^(2*C.nonlinearGates.card)) (ideal (AffineMonotone.child g.val i))) :
          RelativeBound (p*R) (A.roundDown (cutValue C A (AffineMonotone.child g.val i) z))
            (ideal (AffineMonotone.child g.val i)) :=
        round_relative_bound A certificate.factor certificate.zero certificate.spacing
          (factorRank _) beforeCap range (operand i)
      have gateBound := (certificate.positive g f mono l r gate).propagate mono oneStep
        (roundOperand l left) (roundOperand r right)
      rw [← actual] at gateBound
      have rounded := round_relative_bound A certificate.factor certificate.zero certificate.spacing
        oneStep afterCap result gateBound
      have exponent : p*R*R = R^(2*(rank+1)) := by
        dsimp only [p]
        rw [← pow_succ, ← pow_succ]
        exact congrArg (fun j : ℕ => R^j) (by omega)
      change RelativeBound (R^(2*(rank+1)))
        (decodeInputs C A ((roundedCompile C A θ).finalBits x) (.inr g)) (ideal g.val)
      rw [rounded_gate_value C A θ x g f mono l r gate, ← exponent]
      exact rounded
  refine affine_cut_relative C A C.output x (P.finalBits x) _ (factorRank _)
    (certificate.offset _) (fun _ => rfl) ?_
  intro h _
  exact (localBound h).weaken (factorOrder (Nat.mul_le_mul_left 2 (rankCap h)))

end PEqualNP.ResolutionCover.LevelCircuits

namespace PEqualNP.ResolutionCover.LevelCircuits

open AffineMonotone (Circuit MaxOnly baseline deficitSlack minPlus eval child)
open Assignment (Input Approximates BipartitePerfect AtMostMatched matrixWires matrix_assignment_caps)

variable {V : Type} {s m : ℕ}

theorem minPlus_positiveScale (a b : ℝ) (leftNonneg : 0 ≤ a) (rightNonneg : 0 ≤ b) :
    PositiveScale (minPlus a b) := by
  refine ⟨?_, ?_⟩
  · simpa only [minPlus, zero_add] using le_min leftNonneg rightNonneg
  · intro p u v factor _ _
    have left : a ≤ p*a := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right factor leftNonneg
    have right : b ≤ p*b := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right factor rightNonneg
    have scaleLeft : p*u+a ≤ p*(u+a) := by
      rw [mul_add]
      exact add_le_add le_rfl left
    have scaleRight : p*v+b ≤ p*(v+b) := by
      rw [mul_add]
      exact add_le_add le_rfl right
    change min (p*u+a) (p*v+b) ≤ p * min (u+a) (v+b)
    rcases le_total (u+a) (v+b) with order | order
    · rw [min_eq_left order]
      exact (min_le_left _ _).trans scaleLeft
    · rw [min_eq_right order]
      exact (min_le_right _ _).trans scaleRight

/-- All nonlinear operand and output signals of the deficit circuit fit the grid
on binary inputs, with room for the full relative factor. -/
def DeficitFitsGrid (C : Circuit V s) (A : Alphabet (m+1)) (R : ℝ) : Prop :=
  ∀ (x : V → Bool) (g : ↥C.deficit.nonlinearGates) (f : ℝ × ℝ → ℝ) (mono : Monotone f)
    (l r : Fin g.val.val), C.deficit.gates g.val = .nonlinear f mono l r →
    GridFit A (R^(2*C.deficit.nonlinearGates.card))
      (eval C.deficit (MonotoneReal.binary x) (child g.val l)) ∧
    GridFit A (R^(2*C.deficit.nonlinearGates.card))
      (eval C.deficit (MonotoneReal.binary x) (child g.val r)) ∧
    GridFit A (R^(2*C.deficit.nonlinearGates.card))
      (eval C.deficit (MonotoneReal.binary x) g.val)

theorem deficit_relative_certificate (C : Circuit V s) (maxOnly : MaxOnly C) (A : Alphabet (m+1))
    (R : ℝ) (factor : 1 ≤ R) (zero : A.value 0 = 0)
    (spacing : ∀ j : Fin (m+1), 0 < j.val → A.value j.succ ≤ R*A.value j.castSucc)
    (ranges : DeficitFitsGrid C A R) : RelativeCertificate C.deficit A R := by
  refine ⟨factor, zero, spacing, fun u => (AffineMonotone.deficit_cutBias_zero C u).ge, ?_, ranges⟩
  intro g f mono l r gate
  obtain ⟨same, left, right, _⟩ := AffineMonotone.deficit_nonlinear_shape C maxOnly g.val gate
  rw [same]
  exact minPlus_positiveScale _ _ left right

theorem assignment_deficit_caps (n r q : ℕ) (C : Circuit (Input n r) s) (maxOnly : MaxOnly C)
    (ε : ℝ) (approx : Approximates n r (fun w => eval C w C.output) ε)
    (x : (Fin n × Fin n) → Bool) :
    let bits : Input n r → Bool := fun e => !(x e.2)
    (BipartitePerfect x → eval C.deficit (MonotoneReal.binary bits) C.deficit.output ≤
      baseline C C.output - (r : ℝ)*(n : ℝ) + ε) ∧
    (AtMostMatched q x → baseline C C.output - (r : ℝ)*(q : ℝ) - ε ≤
      eval C.deficit (MonotoneReal.binary bits) C.deficit.output) := by
  dsimp only
  let w := MonotoneReal.inputWeights (matrixWires n r) x
  have complements : MonotoneReal.binary (fun e : Input n r => !(x e.2)) =
      fun e => 1-w e := by
    funext e
    change MonotoneReal.bitValue (!(x e.2)) = 1-MonotoneReal.bitValue (x e.2)
    cases bit : x e.2 <;> norm_num [MonotoneReal.bitValue, bit]
  have shift : eval C.deficit (MonotoneReal.binary (fun e : Input n r => !(x e.2))) C.deficit.output =
      baseline C C.output - eval C w C.output := by
    rw [complements]
    exact AffineMonotone.eval_deficit C maxOnly w C.output
  obtain ⟨perfect, capped⟩ := matrix_assignment_caps n r q _ ε approx x
  rw [shift]
  constructor
  · intro full
    have bound : (r : ℝ)*(n : ℝ)-ε ≤ eval C w C.output := perfect full
    linarith only [bound]
  · intro few
    have bound : eval C w C.output ≤ (r : ℝ)*(q : ℝ)+ε := capped few
    linarith only [bound]

/-- Relative compilation separates perfect and capped assignments when the two
deficit bounds remain strictly separated after the full error factor. -/
theorem relative_deficit_assignment_gap (n r q : ℕ) (C : Circuit (Input n r) s)
    (maxOnly : MaxOnly C) (A : Alphabet (m+1)) (R : ℝ) (factor : 1 ≤ R) (zero : A.value 0 = 0)
    (spacing : ∀ j : Fin (m+1), 0 < j.val → A.value j.succ ≤ R*A.value j.castSucc)
    (ranges : DeficitFitsGrid C A R) (ε : ℝ)
    (gap : (baseline C C.output - (r : ℝ)*(n : ℝ) + ε) * R^(2*C.deficit.nonlinearGates.card) <
      baseline C C.output - (r : ℝ)*(q : ℝ) - ε)
    (approx : Approximates n r (fun w => eval C w C.output) ε) :
    ∃ P : Program (Input n r) C.deficit.nonlinearGates (m+1),
      ∀ x : (Fin n × Fin n) → Bool,
        (BipartitePerfect x → P.eval (fun e => !(x e.2)) = false) ∧
        (AtMostMatched q x → P.eval (fun e => !(x e.2)) = true) := by
  let p := R^(2*C.deficit.nonlinearGates.card)
  let low := baseline C C.output - (r : ℝ)*(n : ℝ) + ε
  let high := baseline C C.output - (r : ℝ)*(q : ℝ) - ε
  have positive : 0 < p := pow_pos (zero_lt_one.trans_le factor) _
  have separated : low < high / p := (lt_div_iff₀ positive).mpr gap
  let θ := (low + high / p)/2
  have lower : low < θ := by dsimp only [θ]; linarith only [separated]
  have upper : θ < high / p := by dsimp only [θ]; linarith only [separated]
  have certificate := deficit_relative_certificate C maxOnly A R factor zero spacing ranges
  refine ⟨roundedCompile C.deficit A θ, fun x => ?_⟩
  let bits : Input n r → Bool := fun e => !(x e.2)
  have estimate : RelativeBound p (roundedValue C.deficit A θ bits)
      (eval C.deficit (MonotoneReal.binary bits) C.deficit.output) :=
    relative_compilation C.deficit A θ R certificate bits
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
    simpa only [mul_comm p] using (caps.2 capped).trans estimate.2.2

end PEqualNP.ResolutionCover.LevelCircuits
