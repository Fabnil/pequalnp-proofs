import SparseDisjointAssignment

/-!
# Boolean compilation of equality with an all-one baseline

For a circuit with nonnegative affine weights and binary maxima, compile
equality with the all-one value into an AND/OR circuit. Across an affine
region, its baseline is attained exactly when all cut coordinates with
positive coefficients reach theirs. A maximum uses OR on the operands
that win at the all-one input. These comparisons are fixed for the given
real circuit. The result is a nonuniform existence theorem for an
ordinary circuit with ordered wires, and the size depends only on the
input count and the number of maxima.

The application to assignment gives a monotone separator for perfect
matrices and capped matrices in three cases. These are exact optimization,
integer outputs with additive error below one, and a normalized majorant.
A two-sided approximation also suffices if every perfect matrix already
attains the all-one value. The exact result transfers to the degree-three
perfect 3DM family using its marked weights. All application statements
take the Boolean matching lower bound as an explicit hypothesis.
-/

namespace PEqualNP.ResolutionCover.Assignment

open scoped BigOperators
open AffineMonotone (Circuit CutInputs MaxOnly baseline child child_lt cutBias cutCoeff
  cutCoeff_nonneg cutAffine_eq_of_known eval eval_max_of_gate)

variable {V : Type} {s : ℕ}

/-- The value on a Boolean mask attains its value on the all-one input. -/
def atBaseline (C : Circuit V s) (b : V → Bool) (g : Fin s) : Prop :=
  eval C (Polytope.point b) g = baseline C g

private theorem eval_bound (C : Circuit V s) {w z : V → ℝ} (le : ∀ i, w i ≤ z i)
    (g : Fin s) : eval C w g ≤ eval C z g := by
  conv_lhs => rw [eval]
  conv_rhs => rw [eval]
  cases C.gates g with
  | input i => exact le i
  | affine bias weight nn =>
    exact add_le_add le_rfl (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (eval_bound C le (child g j)) (nn j))
  | nonlinear f mono l r =>
    exact mono ⟨eval_bound C le (child g l), eval_bound C le (child g r)⟩
termination_by g.val
decreasing_by all_goals exact child_lt _ _

theorem eval_monotone (C : Circuit V s) (g : Fin s) : Monotone (fun w => eval C w g) :=
  fun _ _ le => eval_bound C le g

private theorem point_le_one (b : V → Bool) (i : V) : Polytope.point b i ≤ 1 := by
  cases bit : b i <;> simp [Polytope.point, bit]

theorem eval_point_le_baseline (C : Circuit V s) (b : V → Bool) (g : Fin s) :
    eval C (Polytope.point b) g ≤ baseline C g :=
  eval_bound C (point_le_one b) g

/-- A cut attains the baseline exactly when each positive coordinate does. -/
theorem cut_atBaseline_iff [Fintype V] (C : Circuit V s) (b : V → Bool) (g : Fin s) :
    atBaseline C b g ↔ ∀ u : CutInputs C, 0 < cutCoeff C g u →
      u.elim (fun v => b v = true) (fun m => atBaseline C b m.val) := by
  let ones : CutInputs C → ℝ := Sum.elim (fun _ => 1) (fun m => baseline C m.val)
  let masked : CutInputs C → ℝ := Sum.elim (Polytope.point b) (fun m => eval C (Polytope.point b) m.val)
  have onesEval := cutAffine_eq_of_known C g (fun _ => 1) ones (fun _ => rfl) (fun _ _ => rfl)
  have maskEval := cutAffine_eq_of_known C g (Polytope.point b) masked (fun _ => rfl) (fun _ _ => rfl)
  have coordLe (u : CutInputs C) : masked u ≤ ones u := by
    cases u with
    | inl v => exact point_le_one b v
    | inr m => exact eval_point_le_baseline C b m.val
  have saturated (u : CutInputs C) : masked u = ones u ↔
      u.elim (fun v => b v = true) (fun m => atBaseline C b m.val) := by
    cases u with
    | inl v => cases bit : b v <;> simp [masked, ones, Polytope.point, bit]
    | inr m => rfl
  let term (u : CutInputs C) := cutCoeff C g u * (ones u - masked u)
  have nonnegative (u : CutInputs C) : 0 ≤ term u :=
    mul_nonneg (cutCoeff_nonneg C g u) (sub_nonneg.mpr (coordLe u))
  have difference : baseline C g - eval C (Polytope.point b) g = ∑ u, term u := by
    change eval C (fun _ => 1) g - eval C (Polytope.point b) g = _
    rw [← onesEval, ← maskEval]
    simp only [term, mul_sub, Finset.sum_sub_distrib]
    ring
  constructor
  · intro attained u positive
    have vanish : (∑ v, term v) = 0 := by
      rw [← difference]
      exact sub_eq_zero.mpr attained.symm
    have le := Finset.single_le_sum (fun v _ => nonnegative v) (Finset.mem_univ u)
    rw [vanish] at le
    have zeroTerm : cutCoeff C g u * (ones u - masked u) = 0 := le_antisymm le (nonnegative u)
    have zeroDiff := (mul_eq_zero.mp zeroTerm).resolve_left positive.ne'
    exact (saturated u).mp (sub_eq_zero.mp zeroDiff).symm
  · intro attained
    have vanish : (∑ v, term v) = 0 := by
      refine Finset.sum_eq_zero fun v _ => ?_
      by_cases positive : 0 < cutCoeff C g v
      · have same := (saturated v).mpr (attained v positive)
        simp [term, same]
      · have zero := le_antisymm (le_of_not_gt positive) (cutCoeff_nonneg C g v)
        simp [term, zero]
    exact (sub_eq_zero.mp (difference.trans vanish)).symm

/-- A maximum attains its baseline when a baseline-maximizing parent attains
its own baseline. Both parents may qualify in a tie. -/
theorem max_atBaseline_iff (C : Circuit V s) (maxOnly : MaxOnly C) (b : V → Bool) (g : Fin s)
    {f : ℝ × ℝ → ℝ} {mono : Monotone f} {l r : Fin g.val}
    (gate : C.gates g = .nonlinear f mono l r) :
    atBaseline C b g ↔
      (baseline C (child g l) = baseline C g ∧ atBaseline C b (child g l)) ∨
      (baseline C (child g r) = baseline C g ∧ atBaseline C b (child g r)) := by
  have base : baseline C g = max (baseline C (child g l)) (baseline C (child g r)) :=
    eval_max_of_gate C maxOnly (fun _ => 1) g gate
  have baseLeft : baseline C (child g l) ≤ baseline C g := by rw [base]; exact le_max_left _ _
  have baseRight : baseline C (child g r) ≤ baseline C g := by rw [base]; exact le_max_right _ _
  have left := eval_point_le_baseline C b (child g l)
  have right := eval_point_le_baseline C b (child g r)
  unfold atBaseline
  rw [eval_max_of_gate C maxOnly (Polytope.point b) g gate]
  constructor
  · intro attained
    rcases le_total (eval C (Polytope.point b) (child g l))
      (eval C (Polytope.point b) (child g r)) with order | order
    · rw [max_eq_right order] at attained
      have same := le_antisymm baseRight (attained ▸ right)
      exact Or.inr ⟨same, attained.trans same.symm⟩
    · rw [max_eq_left order] at attained
      have same := le_antisymm baseLeft (attained ▸ left)
      exact Or.inl ⟨same, attained.trans same.symm⟩
  · have upper := max_le (left.trans baseLeft) (right.trans baseRight)
    rintro (⟨same, attained⟩ | ⟨same, attained⟩)
    · exact le_antisymm upper ((attained.trans same).symm.le.trans (le_max_left _ _))
    · exact le_antisymm upper ((attained.trans same).symm.le.trans (le_max_right _ _))

end PEqualNP.ResolutionCover.Assignment

namespace PEqualNP.ResolutionCover.Saturation

open PEqualNP.CircuitLowerBounds (Circuit Gate GateOp IsMonoFanInTwo)

structure EarlierMonotone (d : ℕ) (B : Circuit) : Prop where
  basis : IsMonoFanInTwo B
  earlier : ∀ j : Fin B.gates.length, ∀ p ∈ (B.gates.get j).inputs, p < d + j.val

/-- Append one gate and designate its newly created wire as the output. -/
def appendGate (d : ℕ) (B : Circuit) (op : GateOp) (inputs : List ℕ) : Circuit :=
  ⟨B.gates ++ [⟨op, inputs⟩], d + B.size⟩

theorem appendGate_size (d : ℕ) (B : Circuit) (op : GateOp) (inputs : List ℕ) :
    (appendGate d B op inputs).size = B.size + 1 := by
  simp [appendGate, Circuit.size]

theorem appendGate_output_lt (d : ℕ) (B : Circuit) (op : GateOp) (inputs : List ℕ) :
    (appendGate d B op inputs).output < d + (appendGate d B op inputs).size := by
  change d + B.size < d + (appendGate d B op inputs).size
  rw [appendGate_size]
  omega

private theorem wireFold_length (gs : List Gate) (input : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun p => w.getD p false)]) input).length =
      input.length + gs.length := by
  induction gs generalizing input with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]
    omega

theorem wires_length (B : Circuit) (w : List Bool) : (B.wires w).length = w.length + B.size :=
  wireFold_length B.gates w

theorem appendGate_wires (d : ℕ) (B : Circuit) (op : GateOp) (inputs : List ℕ) (w : List Bool) :
    (appendGate d B op inputs).wires w =
      B.wires w ++ [op.eval (inputs.map fun p => (B.wires w).getD p false)] := by
  simp [appendGate, Circuit.wires, List.foldl_append]

theorem appendGate_keeps {d : ℕ} (B : Circuit) (op : GateOp) (inputs : List ℕ)
    (x : Fin d → Bool) (p : ℕ) (valid : p < d + B.size) :
    (appendGate d B op inputs).wireOn x p = B.wireOn x p := by
  unfold Circuit.wireOn
  rw [appendGate_wires]
  exact List.getD_append _ _ _ _ (by simpa only [wires_length, List.length_ofFn] using valid)

theorem appendGate_value {d : ℕ} (B : Circuit) (op : GateOp) (inputs : List ℕ)
    (x : Fin d → Bool) :
    (appendGate d B op inputs).wireOn x (appendGate d B op inputs).output =
      op.eval (inputs.map (B.wireOn x)) := by
  change ((appendGate d B op inputs).wires (List.ofFn x)).getD (d + B.size) false =
    op.eval (inputs.map fun p => (B.wires (List.ofFn x)).getD p false)
  rw [appendGate_wires, List.getD_append_right _ _ _ _ (by simp [wires_length])]
  simp [wires_length]

theorem appendGate_shape {d : ℕ} (B : Circuit) (shape : EarlierMonotone d B)
    (op : GateOp) (inputs : List ℕ) (allowed : op = .and ∨ op = .or)
    (arity : inputs.length ≤ 2) (valid : ∀ p ∈ inputs, p < d + B.size) :
    EarlierMonotone d (appendGate d B op inputs) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro g hg
    rcases List.mem_append.mp hg with prev | last
    · exact shape.basis.1 g prev
    · rcases List.mem_singleton.mp last with rfl
      exact allowed
  · intro g hg
    rcases List.mem_append.mp hg with prev | last
    · exact shape.basis.2 g prev
    · rcases List.mem_singleton.mp last with rfl
      exact arity
  · let added : Gate := ⟨op, inputs⟩
    change ∀ j : Fin (B.gates ++ [added]).length,
      ∀ p ∈ ((B.gates ++ [added]).get j).inputs, p < d + j.val
    intro j p hp
    by_cases previous : j.val < B.gates.length
    · have gate : (B.gates ++ [added]).get j = B.gates.get ⟨j.val, previous⟩ := by
        simp only [List.get_eq_getElem]
        exact List.getElem_append_left previous
      rw [gate] at hp
      exact shape.earlier ⟨j.val, previous⟩ p hp
    · have below : j.val < B.gates.length + 1 := by
        simpa only [List.length_append, List.length_singleton] using j.isLt
      have lastIndex : j.val = B.gates.length := by omega
      have gate : (B.gates ++ [added]).get j = added := by
        simp only [List.get_eq_getElem]
        rw [List.getElem_append_right lastIndex.ge]
        simp [lastIndex]
      rw [gate] at hp
      simpa only [Circuit.size, lastIndex] using valid p hp

theorem appendMonotoneGate {d : ℕ} (B : Circuit) (shape : EarlierMonotone d B)
    (op : GateOp) (inputs : List ℕ) (allowed : op = .and ∨ op = .or)
    (arity : inputs.length ≤ 2) (valid : ∀ p ∈ inputs, p < d + B.size) :
    ∃ E : Circuit, E.size = B.size + 1 ∧ EarlierMonotone d E ∧
      (∀ (x : Fin d → Bool) (p : ℕ), p < d + B.size → E.wireOn x p = B.wireOn x p) ∧
      E.output < d + E.size ∧
      ∀ x : Fin d → Bool, E.wireOn x E.output = op.eval (inputs.map (B.wireOn x)) :=
  ⟨appendGate d B op inputs, appendGate_size d B op inputs,
    appendGate_shape B shape op inputs allowed arity valid, appendGate_keeps B op inputs,
    appendGate_output_lt d B op inputs, appendGate_value B op inputs⟩

/-- Fold a finite family of existing wires using binary AND. The seed is the
zero-input AND, so the result covers the empty family as well. -/
theorem appendConjunction {d : ℕ} {U : Type*} (B : Circuit) (shape : EarlierMonotone d B)
    (S : Finset U) (read : U → ℕ) (valid : ∀ u ∈ S, read u < d + B.size) :
    ∃ E : Circuit, B.size ≤ E.size ∧ E.size ≤ B.size + S.card + 1 ∧ EarlierMonotone d E ∧
      (∀ (x : Fin d → Bool) (p : ℕ), p < d + B.size → E.wireOn x p = B.wireOn x p) ∧
      E.output < d + E.size ∧
      ∀ x : Fin d → Bool, E.wireOn x E.output = true ↔ ∀ u ∈ S, B.wireOn x (read u) = true := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨E, size, form, keep, output, value⟩ :=
      appendMonotoneGate B shape .and [] (Or.inl rfl) (by simp) (by simp)
    refine ⟨E, by omega, by simpa only [Finset.card_empty, Nat.add_zero] using size.le,
      form, keep, output, ?_⟩
    intro x
    rw [value]
    simp [GateOp.eval]
  | @insert u S notMem ih =>
    obtain ⟨E, lower, upper, form, keep, output, correct⟩ :=
      ih (fun v hv => valid v (Finset.mem_insert_of_mem hv))
    have oldValid : read u < d + B.size := valid u (Finset.mem_insert_self _ _)
    have inside : ∀ p ∈ [read u, E.output], p < d + E.size := by
      intro p hp
      rcases List.mem_cons.mp hp with rfl | tail
      · exact oldValid.trans_le (Nat.add_le_add_left lower _)
      · rcases List.mem_singleton.mp tail with rfl
        exact output
    obtain ⟨F, size, formF, keepF, outputF, value⟩ :=
      appendMonotoneGate E form .and [read u, E.output] (Or.inl rfl) (by simp) inside
    refine ⟨F, by omega, ?_, formF, ?_, outputF, ?_⟩
    · rw [Finset.card_insert_of_notMem notMem]
      omega
    · intro x p old
      exact (keepF x p (old.trans_le (Nat.add_le_add_left lower _))).trans (keep x p old)
    · intro x
      rw [value]
      simp only [List.map_cons, List.map_nil, GateOp.eval, List.all_cons, List.all_nil, id_eq,
        Bool.and_true, Bool.and_eq_true_iff]
      rw [keep x (read u) oldValid, correct x, Finset.forall_mem_insert]

end PEqualNP.ResolutionCover.Saturation

namespace PEqualNP.ResolutionCover.Assignment

open MonotoneReal (binary bitValue inputWeights projectInput)
open scoped BigOperators

@[simp] theorem matrix_inputWeights_true (n r : ℕ) :
    inputWeights (matrixWires n r) (fun _ => true) = (fun _ => 1) := by
  funext t
  rfl

private theorem perfect_true (n : ℕ) :
    BipartitePerfect (fun _ : Fin n × Fin n => true) :=
  ⟨Equiv.refl _, fun _ => rfl⟩

private theorem matrix_weights_le_one (n : ℕ) (x : (Fin n × Fin n) → Bool) :
    inputWeights (matrixWires n 1) x ≤ (fun _ => 1) := by
  intro t
  change bitValue (x t.2) ≤ 1
  cases x t.2 <;> simp [bitValue]

/-- Once perfect inputs are saturated, the usual two-sided error gap puts all
capped inputs strictly below the all-one value. -/
theorem matrix_saturation_of_exact_positives (n q : ℕ) (F : (Input n 1 → ℝ) → ℝ) (ε : ℝ)
    (gap : 2 * ε < (n : ℝ) - (q : ℝ)) (approx : Approximates n 1 F ε)
    (saturated : ∀ x, BipartitePerfect x → F (inputWeights (matrixWires n 1) x) = F (fun _ => 1))
    (x : (Fin n × Fin n) → Bool) :
    (BipartitePerfect x → F (inputWeights (matrixWires n 1) x) = F (fun _ => 1)) ∧
    (AtMostMatched q x → F (inputWeights (matrixWires n 1) x) < F (fun _ => 1)) := by
  refine ⟨saturated x, ?_⟩
  intro limited
  have gap' : 2 * ε < ((1 : ℕ) : ℝ) * ((n : ℝ) - (q : ℝ)) := by
    simpa only [Nat.cast_one, one_mul] using gap
  have top := (matrix_assignment_gap n 1 q F ε gap' approx (fun _ => true)).1 (perfect_true n)
  have below := (matrix_assignment_gap n 1 q F ε gap' approx x).2 limited
  simpa only [matrix_inputWeights_true] using below.trans_le top

/-- Calibration at the all-one input lets the entire gap `n-q` absorb the
upper error on capped inputs. -/
theorem matrix_saturation_of_calibration (n q : ℕ) (F : (Input n 1 → ℝ) → ℝ) (ε : ℝ)
    (gap : ε < (n : ℝ) - (q : ℝ)) (mono : Monotone F) (peak : F (fun _ => 1) = (n : ℝ))
    (lower : ∀ x, BipartitePerfect x → (n : ℝ) ≤ F (inputWeights (matrixWires n 1) x))
    (upper : ∀ x, AtMostMatched q x → F (inputWeights (matrixWires n 1) x) ≤ (q : ℝ) + ε)
    (x : (Fin n × Fin n) → Bool) :
    (BipartitePerfect x → F (inputWeights (matrixWires n 1) x) = F (fun _ => 1)) ∧
    (AtMostMatched q x → F (inputWeights (matrixWires n 1) x) < F (fun _ => 1)) := by
  constructor
  · intro perfect
    apply le_antisymm (mono (matrix_weights_le_one n x))
    rw [peak]
    exact lower x perfect
  · intro limited
    rw [peak]
    linarith only [upper x limited, gap]

/-- A calibrated majorant of assignment scores is saturated on all perfect inputs. -/
theorem matrix_saturation_of_calibrated_majorant (n q : ℕ) (F : (Input n 1 → ℝ) → ℝ) (ε : ℝ)
    (gap : ε < (n : ℝ) - (q : ℝ)) (mono : Monotone F) (peak : F (fun _ => 1) = (n : ℝ))
    (majorant : ∀ x P, score (inputWeights (matrixWires n 1) x) P ≤ F (inputWeights (matrixWires n 1) x))
    (approx : Approximates n 1 F ε) (x : (Fin n × Fin n) → Bool) :
    (BipartitePerfect x → F (inputWeights (matrixWires n 1) x) = F (fun _ => 1)) ∧
    (AtMostMatched q x → F (inputWeights (matrixWires n 1) x) < F (fun _ => 1)) := by
  apply matrix_saturation_of_calibration n q F ε gap mono peak _ _ x
  · rintro y ⟨p, edges⟩
    have exact_score : score (inputWeights (matrixWires n 1) y) (fun _ => p) = (n : ℝ) := by
      simp [score, matrixWires, inputWeights, projectInput, binary, bitValue, edges, nsmul_eq_mul]
    exact exact_score ▸ majorant y (fun _ => p)
  · intro y limited
    simpa only [Nat.cast_one, one_mul] using (matrix_assignment_caps n 1 q F ε approx y).2 limited

/-- An integer-valued binary approximation of sufficiently small error is
exact on matrices with a perfect assignment. -/
theorem integer_matrix_value_on_perfect (n : ℕ) (F : (Input n 1 → ℝ) → ℝ) (ε : ℝ)
    (small : ε < 1) (approx : Approximates n 1 F ε)
    (integral : ∀ x, ∃ z : ℤ, F (inputWeights (matrixWires n 1) x) = (z : ℝ))
    (x : (Fin n × Fin n) → Bool) (perfect : BipartitePerfect x) :
    F (inputWeights (matrixWires n 1) x) = (n : ℝ) := by
  have atMost : AtMostMatched n x := by
    intro p
    simpa only [Fintype.card_fin] using
      (Finset.univ.filter (fun i : Fin n => x (i, p i) = true)).card_le_univ
  obtain ⟨lo, hi⟩ := matrix_assignment_caps n 1 n F ε approx x
  have lower : (n : ℝ) - ε ≤ F (inputWeights (matrixWires n 1) x) := by
    simpa only [Nat.cast_one, one_mul] using lo perfect
  have upper : F (inputWeights (matrixWires n 1) x) ≤ (n : ℝ) + ε := by
    simpa only [Nat.cast_one, one_mul] using hi atMost
  obtain ⟨z, hz⟩ := integral x
  have lowReal : ((n : ℤ) : ℝ) - 1 < (z : ℝ) := by
    rw [Int.cast_natCast, ← hz]
    linarith only [lower, small]
  have highReal : (z : ℝ) < ((n : ℤ) : ℝ) + 1 := by
    rw [Int.cast_natCast, ← hz]
    linarith only [upper, small]
  have lowInt : (n : ℤ) - 1 < z := by exact_mod_cast lowReal
  have highInt : z < (n : ℤ) + 1 := by exact_mod_cast highReal
  have same : z = (n : ℤ) := by omega
  simpa only [same, Int.cast_natCast] using hz

theorem matrix_saturation_of_integer_positives (n : ℕ) (F : (Input n 1 → ℝ) → ℝ) (ε : ℝ)
    (small : ε < 1) (approx : Approximates n 1 F ε)
    (integral : ∀ x, ∃ z : ℤ, F (inputWeights (matrixWires n 1) x) = (z : ℝ))
    (x : (Fin n × Fin n) → Bool) (perfect : BipartitePerfect x) :
    F (inputWeights (matrixWires n 1) x) = F (fun _ => 1) := by
  have value := integer_matrix_value_on_perfect n F ε small approx integral x perfect
  have top := integer_matrix_value_on_perfect n F ε small approx integral (fun _ => true) (perfect_true n)
  simpa only [matrix_inputWeights_true] using value.trans top.symm

/-- Integrality preserves the entire integer gap between perfect and capped scores. -/
theorem matrix_saturation_of_integral_gap (n q : ℕ) (F : (Input n 1 → ℝ) → ℝ) (ε : ℝ)
    (small : ε < 1) (gap : q < n) (approx : Approximates n 1 F ε)
    (integral : ∀ x, ∃ z : ℤ, F (inputWeights (matrixWires n 1) x) = (z : ℝ))
    (x : (Fin n × Fin n) → Bool) :
    (BipartitePerfect x → F (inputWeights (matrixWires n 1) x) = F (fun _ => 1)) ∧
    (AtMostMatched q x → F (inputWeights (matrixWires n 1) x) < F (fun _ => 1)) := by
  refine ⟨matrix_saturation_of_integer_positives n F ε small approx integral x, ?_⟩
  intro limited
  have upper : F (inputWeights (matrixWires n 1) x) ≤ (q : ℝ) + ε := by
    simpa only [Nat.cast_one, one_mul] using (matrix_assignment_caps n 1 q F ε approx x).2 limited
  obtain ⟨z, value⟩ := integral x
  have strictReal : (z : ℝ) < ((q : ℤ) : ℝ) + 1 := by
    rw [Int.cast_natCast, ← value]
    linarith only [upper, small]
  have strictInt : z < (q : ℤ) + 1 := by exact_mod_cast strictReal
  have integralUpper : z ≤ (q : ℤ) := by omega
  have capped : F (inputWeights (matrixWires n 1) x) ≤ (q : ℝ) := by
    rw [value]
    exact_mod_cast integralUpper
  have top := integer_matrix_value_on_perfect n F ε small approx integral (fun _ => true) (perfect_true n)
  rw [matrix_inputWeights_true] at top
  rw [top]
  exact capped.trans_lt (by exact_mod_cast gap)

end PEqualNP.ResolutionCover.Assignment

namespace PEqualNP.ResolutionCover.Saturation

open PEqualNP.CircuitLowerBounds (Circuit GateOp)
open AffineMonotone (CutInputs MaxOnly child child_lt baseline cutCoeff cutCoeff_zero_of_later)
open Assignment (atBaseline cut_atBaseline_iff max_atBaseline_iff)

variable {V : Type} {s : ℕ}

private noncomputable abbrev fromBits [Fintype V] (x : Fin (Fintype.card V) → Bool) : V → Bool :=
  fun v => x ((Fintype.equivFin V) v)

private structure SaturatedPrefix [Fintype V] (C : AffineMonotone.Circuit V s) (j : ℕ)
    (B : Circuit) (read : CutInputs C → ℕ) : Prop where
  valid : ∀ u, read u < Fintype.card V + B.size
  input : ∀ x v, B.wireOn x (read (.inl v)) = fromBits x v
  nonlinear : ∀ x (m : ↥C.nonlinearGates), m.val.val < j →
    (B.wireOn x (read (.inr m)) = true ↔ atBaseline C (fromBits x) m.val)

private theorem SaturatedPrefix.extend [Fintype V] {C : AffineMonotone.Circuit V s}
    {j : ℕ} {B E : Circuit} {read : CutInputs C → ℕ}
    (known : SaturatedPrefix C j B read) (larger : B.size ≤ E.size)
    (keep : ∀ (x : Fin (Fintype.card V) → Bool) i, i < Fintype.card V + B.size →
      E.wireOn x i = B.wireOn x i) : SaturatedPrefix C j E read := by
  refine ⟨fun u => (known.valid u).trans_le (Nat.add_le_add_left larger _), ?_, ?_⟩
  · intro x v
    rw [keep x _ (known.valid _)]
    exact known.input x v
  · intro x m earlier
    rw [keep x _ (known.valid _)]
    exact known.nonlinear x m earlier

private def countNonlinearBefore (C : AffineMonotone.Circuit V s) (j : ℕ) : ℕ :=
  (C.nonlinearGates.filter (fun g => g.val < j)).card

private theorem countNonlinearBefore_zero (C : AffineMonotone.Circuit V s) : countNonlinearBefore C 0 = 0 := by
  simp [countNonlinearBefore]

private theorem countNonlinearBefore_full (C : AffineMonotone.Circuit V s) :
    countNonlinearBefore C s = C.nonlinearGates.card := by
  simp [countNonlinearBefore]

private theorem countNonlinearBefore_step (C : AffineMonotone.Circuit V s) (g : Fin s) :
    countNonlinearBefore C (g.val+1) = countNonlinearBefore C g.val +
      if g ∈ C.nonlinearGates then 1 else 0 := by
  classical
  let earlier := C.nonlinearGates.filter (fun j => j.val < g.val)
  let next := C.nonlinearGates.filter (fun j => j.val < g.val+1)
  change next.card = earlier.card + if g ∈ C.nonlinearGates then 1 else 0
  have different {j : Fin s} (ne : j ≠ g) : j.val < g.val+1 ↔ j.val < g.val := by
    have := fun same : j.val = g.val => ne (Fin.ext same)
    omega
  by_cases included : g ∈ C.nonlinearGates
  · have h : next = insert g earlier := by
      ext j
      by_cases same : j = g
      · subst j
        simp [next, included]
      · simp only [next, earlier, Finset.mem_filter, Finset.mem_insert, same, false_or, different same]
    rw [h, Finset.card_insert_of_notMem (by simp [earlier]), ite_eq_left included]
  · have h : next = earlier := by
      ext j
      by_cases same : j = g
      · subst j
        simp [next, earlier, included]
      · simp only [next, earlier, Finset.mem_filter, different same]
    simp [h, included]


private theorem initialPrefix [Fintype V] (C : AffineMonotone.Circuit V s) :
    ∃ (B : Circuit) (read : CutInputs C → ℕ), B.size = 1 ∧
      EarlierMonotone (Fintype.card V) B ∧ SaturatedPrefix C 0 B read := by
  let B₀ : Circuit := ⟨[], 0⟩
  have shape : EarlierMonotone (Fintype.card V) B₀ := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro g hg
      simp [B₀] at hg
    · intro g hg
      simp [B₀] at hg
    · intro j
      exact (Fin.elim0 j)
  obtain ⟨B, size, shape', keep, out, _⟩ :=
    appendMonotoneGate B₀ shape GateOp.or [] (by simp) (by decide) (by simp)
  let read : CutInputs C → ℕ := Sum.elim (fun v => (Fintype.equivFin V v).val) (fun _ => B.output)
  have inputsValid (v : V) : (Fintype.equivFin V v).val < Fintype.card V + B₀.size := by
    simp [B₀, Circuit.size]
  refine ⟨B, read, by simpa [B₀, Circuit.size] using size, shape', ?_⟩
  refine ⟨?_, ?_, fun _ _ before => (Nat.not_lt_zero _ before).elim⟩
  · intro u
    cases u with
    | inl v =>
      change (Fintype.equivFin V v).val < Fintype.card V + B.size
      exact (inputsValid v).trans_le (Nat.add_le_add_left (by omega) _)
    | inr m => exact out
  · intro x v
    change B.wireOn x (Fintype.equivFin V v).val = fromBits x v
    rw [keep x _ (inputsValid v)]
    simp [Circuit.wireOn, B₀, Circuit.wires]

private theorem appendSaturatedCut [Fintype V] (C : AffineMonotone.Circuit V s)
    (j : ℕ) (B : Circuit) (shape : EarlierMonotone (Fintype.card V) B)
    (read : CutInputs C → ℕ) (known : SaturatedPrefix C j B read)
    (g : Fin s) (earlier : g.val < j) :
    ∃ E : Circuit, B.size ≤ E.size ∧ E.size ≤ B.size + Fintype.card (CutInputs C) + 1 ∧
      EarlierMonotone (Fintype.card V) E ∧
      (∀ (x : Fin (Fintype.card V) → Bool) i, i < Fintype.card V + B.size →
        E.wireOn x i = B.wireOn x i) ∧
      E.output < Fintype.card V + E.size ∧ SaturatedPrefix C j E read ∧
      ∀ x, E.wireOn x E.output = true ↔ atBaseline C (fromBits x) g := by
  classical
  let deps : Finset (CutInputs C) := Finset.univ.filter (fun u => 0 < cutCoeff C g u)
  obtain ⟨E, low, high, shape', keep, out, value⟩ :=
    appendConjunction B shape deps read (fun u _ => known.valid u)
  have cap : deps.card ≤ Fintype.card (CutInputs C) := deps.card_le_univ
  refine ⟨E, low, by omega, shape', keep, out, known.extend low keep, ?_⟩
  intro x
  have dep (u : CutInputs C) (mem : u ∈ deps) :
      B.wireOn x (read u) = true ↔
      u.elim (fun v => fromBits x v = true) (fun m => atBaseline C (fromBits x) m.val) := by
    cases u with
    | inl v =>
      change B.wireOn x (read (.inl v)) = true ↔ fromBits x v = true
      rw [known.input]
    | inr m =>
      have prior : m.val.val < j := by
        by_contra! later
        have zero := cutCoeff_zero_of_later C g m (by omega)
        have positive := (Finset.mem_filter.mp mem).2
        rw [zero] at positive
        exact (lt_irrefl 0 positive)
      exact known.nonlinear x m prior
  rw [value, cut_atBaseline_iff]
  constructor
  · intro all u positive
    have mem : u ∈ deps := Finset.mem_filter.mpr ⟨Finset.mem_univ _, positive⟩
    exact (dep u mem).mp (all u mem)
  · intro all u mem
    exact (dep u mem).mpr (all u (Finset.mem_filter.mp mem).2)

private theorem appendSaturatedMaximum [Fintype V] (C : AffineMonotone.Circuit V s)
    (maxOnly : MaxOnly C) (g : Fin s) (f : ℝ × ℝ → ℝ) (mono : Monotone f)
    (l r : Fin g.val) (gate : C.gates g = .nonlinear f mono l r)
    (B : Circuit) (shape : EarlierMonotone (Fintype.card V) B)
    (read : CutInputs C → ℕ) (known : SaturatedPrefix C g.val B read) :
    ∃ (E : Circuit) (read' : CutInputs C → ℕ),
      E.size ≤ B.size + (2 * (Fintype.card (CutInputs C) + 1) + 1) ∧
      EarlierMonotone (Fintype.card V) E ∧ SaturatedPrefix C (g.val+1) E read' := by
  classical
  obtain ⟨BL, lowL, highL, shapeL, _, outL, knownL, valueL⟩ :=
    appendSaturatedCut C g.val B shape read known (child g l) (child_lt _ _)
  obtain ⟨BR, lowR, highR, shapeR, keepR, outR, knownR, valueR⟩ :=
    appendSaturatedCut C g.val BL shapeL read knownL (child g r) (child_lt _ _)
  let inputs := (if baseline C (child g l) = baseline C g then [BL.output] else []) ++
    (if baseline C (child g r) = baseline C g then [BR.output] else [])
  have small : inputs.length ≤ 2 := by
    by_cases winL : baseline C (child g l) = baseline C g <;>
      by_cases winR : baseline C (child g r) = baseline C g <;>
      simp [inputs, winL, winR]
  have validSingle (condition : Prop) [Decidable condition] (p : ℕ)
      (inside : p < Fintype.card V + BR.size) (i : ℕ) (mem : i ∈ if condition then [p] else []) :
      i < Fintype.card V + BR.size := by
    by_cases on : condition
    · have equal : i = p := by simpa [on] using mem
      exact equal.symm ▸ inside
    · simp [on] at mem
  have inBounds (i : ℕ) (mem : i ∈ inputs) : i < Fintype.card V + BR.size := by
    have leftValid : BL.output < Fintype.card V + BR.size :=
      outL.trans_le (Nat.add_le_add_left lowR _)
    rcases List.mem_append.mp mem with left | right
    · exact validSingle _ _ leftValid i left
    · exact validSingle _ _ outR i right
  obtain ⟨E, nE, shapeE, keepE, outE, valueE⟩ :=
    appendMonotoneGate BR shapeR GateOp.or inputs (by simp) small inBounds
  let read' : CutInputs C → ℕ
    | .inl v => read (.inl v)
    | .inr m => if m.val = g then E.output else read (.inr m)
  have knownE : SaturatedPrefix C g.val E read := knownR.extend (by omega) keepE
  have current (x : Fin (Fintype.card V) → Bool) :
      E.wireOn x E.output = true ↔ atBaseline C (fromBits x) g := by
    rw [valueE, max_atBaseline_iff C maxOnly (fromBits x) g gate]
    by_cases winL : baseline C (child g l) = baseline C g <;>
      by_cases winR : baseline C (child g r) = baseline C g <;>
      simp [inputs, winL, winR, GateOp.eval, keepR x _ outL, valueL x, valueR x]
  refine ⟨E, read', by omega, shapeE, ⟨?_, knownE.input, ?_⟩⟩
  · intro u
    cases u with
    | inl v => exact knownE.valid (.inl v)
    | inr m =>
      change (if m.val = g then E.output else read (.inr m)) < Fintype.card V + E.size
      split
      · exact outE
      · exact knownE.valid (.inr m)
  · intro x m before
    by_cases same : m.val = g
    · simpa only [read', ite_eq_left same, same] using current x
    · have different : m.val.val ≠ g.val := fun eq => same (Fin.ext eq)
      simpa only [read', ite_eq_right same] using knownE.nonlinear x m (by omega)

/-- Compile equality with the all-one value into an ordinary fan-in-two
monotone circuit. Only input count and maximum count enter the budget. -/
theorem compile_baseline_eq [Fintype V] (C : AffineMonotone.Circuit V s) (maxOnly : MaxOnly C) :
    ∃ B : Circuit, EarlierMonotone (Fintype.card V) B ∧ B.output < Fintype.card V + B.size ∧
      B.size ≤ ScaledMaxPlus.compressionBudget (Fintype.card V) C.nonlinearGates.card ∧
      ∀ x : Fin (Fintype.card V) → Bool,
        B.eval (List.ofFn x) = true ↔ atBaseline C (fun v => x (Fintype.equivFin V v)) C.output := by
  classical
  let q := Fintype.card (CutInputs C)
  let cost := 2 * (q + 1) + 1
  have compiled (j : ℕ) : j ≤ s →
      ∃ (B : Circuit) (read : CutInputs C → ℕ),
        B.size ≤ 1 + cost * countNonlinearBefore C j ∧
        EarlierMonotone (Fintype.card V) B ∧ SaturatedPrefix C j B read := by
    induction j with
    | zero =>
      intro _
      obtain ⟨B, read, size, good, known⟩ := initialPrefix C
      exact ⟨B, read, by simp [size, countNonlinearBefore_zero], good, known⟩
    | succ j ih =>
      intro within
      let g : Fin s := ⟨j, by omega⟩
      obtain ⟨B, read, size, shape, known⟩ := ih (by omega)
      have counts := countNonlinearBefore_step C g
      by_cases counted : g ∈ C.nonlinearGates
      · have nonlinear :
          ∃ (f : ℝ × ℝ → ℝ) (mono : Monotone f) (l r : Fin g.val),
            C.gates g = .nonlinear f mono l r := by
          have truth := (C.mem_nonlinearGates g).mp counted
          cases gate : C.gates g <;> simp [AffineMonotone.Circuit.isNonlinear, gate] at truth
          exact ⟨_, _, _, _, rfl⟩
        obtain ⟨f, mono, l, r, gate⟩ := nonlinear
        obtain ⟨E, read', more, good, ready⟩ :=
          appendSaturatedMaximum C maxOnly g f mono l r gate B shape read known
        have count : countNonlinearBefore C (j+1) = countNonlinearBefore C j + 1 := by
          simpa only [ite_eq_left counted, g] using counts
        refine ⟨E, read', ?_, good, ready⟩
        rw [count, Nat.mul_add, Nat.mul_one]
        change E.size ≤ B.size + cost at more
        omega
      · have count : countNonlinearBefore C (j+1) = countNonlinearBefore C j := by
          simpa only [ite_eq_right counted, Nat.add_zero, g] using counts
        refine ⟨B, read, count.symm ▸ size, shape, ⟨known.valid, known.input, ?_⟩⟩
        intro x m before
        have different : m.val.val ≠ j := by
          intro eq
          exact counted ((show m.val = g from Fin.ext eq) ▸ m.property)
        exact known.nonlinear x m (by omega)
  obtain ⟨B, read, size, shape, known⟩ := compiled s le_rfl
  obtain ⟨E, _, expansion, good, _, valid, _, answer⟩ :=
    appendSaturatedCut C s B shape read known C.output C.output.isLt
  refine ⟨E, good, valid, ?_, answer⟩
  have total : E.size ≤ 1 + cost * countNonlinearBefore C s + (q+1) := by
    change E.size ≤ B.size + q + 1 at expansion
    omega
  rw [countNonlinearBefore_full] at total
  have budget : Fintype.card V + (1 + cost * C.nonlinearGates.card + (q+1)) =
      ScaledMaxPlus.compressionBudget (Fintype.card V) C.nonlinearGates.card := by
    simp only [cost, q, Fintype.card_sum, Fintype.card_coe, ScaledMaxPlus.compressionBudget]
    ring
  exact budget ▸ total.trans (Nat.le_add_left _ _)

end PEqualNP.ResolutionCover.Saturation

namespace PEqualNP.ResolutionCover.Saturation

open PEqualNP.CircuitLowerBounds (Circuit)
open Assignment (Input Approximates BipartitePerfect AtMostMatched atBaseline matrixWires score
  eval_monotone matrix_saturation_of_exact_positives matrix_saturation_of_calibrated_majorant
  matrix_saturation_of_integral_gap matrix_inputWeights_true matrix_assignment_caps)
open AffineMonotone (MaxOnly eval baseline)
open MonotoneReal (inputWeights)

variable {s : ℕ}

/-- A row-column mask in the input order of the circuit compiler. -/
noncomputable def matrixInput (n : ℕ) (x : Fin n × Fin n → Bool) : List Bool :=
  List.ofFn fun i => x ((Fintype.equivFin (Input n 1)).symm i).2

def AssignmentSeparator (n q : ℕ) (B : Circuit) : Prop :=
  ∀ x : Fin n × Fin n → Bool,
    (BipartitePerfect x → B.eval (matrixInput n x) = true) ∧
    (AtMostMatched q x → B.eval (matrixInput n x) = false)

/-- A Boolean lower bound that can be supplied by an independent matching theorem. -/
def AssignmentLower (n q L : ℕ) : Prop :=
  ∀ B : Circuit, EarlierMonotone (Fintype.card (Input n 1)) B →
    B.output < Fintype.card (Input n 1) + B.size →
    AssignmentSeparator n q B → L ≤ B.size

theorem saturated_assignment_compiler (n q : ℕ) (C : AffineMonotone.Circuit (Input n 1) s)
    (maxOnly : MaxOnly C)
    (separates : ∀ x : Fin n × Fin n → Bool,
      (BipartitePerfect x → eval C (inputWeights (matrixWires n 1) x) C.output = baseline C C.output) ∧
      (AtMostMatched q x → eval C (inputWeights (matrixWires n 1) x) C.output < baseline C C.output)) :
    ∃ B : Circuit, EarlierMonotone (Fintype.card (Input n 1)) B ∧
      B.output < Fintype.card (Input n 1) + B.size ∧
      B.size ≤ ScaledMaxPlus.compressionBudget (n*n) C.nonlinearGates.card ∧
      AssignmentSeparator n q B := by
  obtain ⟨B, shape, out, size, detects⟩ := compile_baseline_eq C maxOnly
  refine ⟨B, shape, out, ?_, ?_⟩
  · simpa only [Input, Fintype.card_prod, Fintype.card_fin, one_mul] using size
  · intro x
    let flat := fun i => x ((Fintype.equivFin (Input n 1)).symm i).2
    have decoded : (fun v => flat (Fintype.equivFin (Input n 1) v)) = fun v => x v.2 := by
      funext v
      simp [flat]
    have answer := detects flat
    rw [decoded] at answer
    change B.eval (matrixInput n x) = true ↔
      eval C (inputWeights (matrixWires n 1) x) C.output = baseline C C.output at answer
    refine ⟨fun yes => answer.mpr ((separates x).1 yes), ?_⟩
    intro no
    cases bit : B.eval (matrixInput n x) with
    | false => rfl
    | true => exact (ne_of_lt ((separates x).2 no) (answer.mp bit)).elim

theorem saturated_assignment_lower_bound (n q L : ℕ) (C : AffineMonotone.Circuit (Input n 1) s)
    (maxOnly : MaxOnly C)
    (separates : ∀ x : Fin n × Fin n → Bool,
      (BipartitePerfect x → eval C (inputWeights (matrixWires n 1) x) C.output = baseline C C.output) ∧
      (AtMostMatched q x → eval C (inputWeights (matrixWires n 1) x) C.output < baseline C C.output))
    (lower : AssignmentLower n q L) :
    L ≤ ScaledMaxPlus.compressionBudget (n*n) C.nonlinearGates.card := by
  obtain ⟨B, shape, out, size, computes⟩ := saturated_assignment_compiler n q C maxOnly separates
  exact (lower B shape out computes).trans size

/-- If all perfect matrices attain the baseline, both additive error margins
are available to separate the capped negative inputs. -/
theorem saturated_approx_assignment_lower_bound (n q L : ℕ)
    (C : AffineMonotone.Circuit (Input n 1) s) (maxOnly : MaxOnly C) (ε : ℝ)
    (gap : 2*ε < (n : ℝ)-(q : ℝ)) (approx : Approximates n 1 (fun w => eval C w C.output) ε)
    (saturated : ∀ x, BipartitePerfect x →
      eval C (inputWeights (matrixWires n 1) x) C.output = baseline C C.output)
    (lower : AssignmentLower n q L) :
    L ≤ ScaledMaxPlus.compressionBudget (n*n) C.nonlinearGates.card :=
  saturated_assignment_lower_bound n q L C maxOnly
    (matrix_saturation_of_exact_positives n q (fun w => eval C w C.output) ε gap approx saturated)
    lower

private theorem exact_matrix_value_on_perfect (n : ℕ) (F : (Input n 1 → ℝ) → ℝ)
    (approx : Approximates n 1 F 0) (x : Fin n × Fin n → Bool) (yes : BipartitePerfect x) :
    F (inputWeights (matrixWires n 1) x) = (n : ℝ) := by
  have atMost : AtMostMatched n x := by
    intro p
    simpa only [Fintype.card_fin] using (Finset.univ.filter (fun i : Fin n => x (i,p i) = true)).card_le_univ
  obtain ⟨lo, hi⟩ := matrix_assignment_caps n 1 n F 0 approx x
  apply le_antisymm
  · simpa only [Nat.cast_one, one_mul, add_zero] using hi atMost
  · simpa only [Nat.cast_one, one_mul, sub_zero] using lo yes

theorem exact_assignment_lower_bound (n q L : ℕ) (gap : q<n)
    (C : AffineMonotone.Circuit (Input n 1) s) (maxOnly : MaxOnly C)
    (approx : Approximates n 1 (fun w => eval C w C.output) 0) (lower : AssignmentLower n q L) :
    L ≤ ScaledMaxPlus.compressionBudget (n*n) C.nonlinearGates.card := by
  apply saturated_approx_assignment_lower_bound n q L C maxOnly 0 _ approx _ lower
  · have castGap : (q : ℝ) < (n : ℝ) := Nat.cast_lt.mpr gap
    linarith only [castGap]
  · intro x yes
    have topYes : BipartitePerfect (fun _ : Fin n × Fin n => true) := ⟨Equiv.refl _, fun _ => rfl⟩
    have value := exact_matrix_value_on_perfect n _ approx x yes
    have top := exact_matrix_value_on_perfect n _ approx (fun _ => true) topYes
    simpa only [baseline, matrix_inputWeights_true] using value.trans top.symm

theorem integral_assignment_lower_bound (n q L : ℕ) (gap : q<n)
    (C : AffineMonotone.Circuit (Input n 1) s) (maxOnly : MaxOnly C) (ε : ℝ)
    (small : ε < 1) (approx : Approximates n 1 (fun w => eval C w C.output) ε)
    (integral : ∀ x, ∃ z : ℤ, eval C (inputWeights (matrixWires n 1) x) C.output = (z : ℝ))
    (lower : AssignmentLower n q L) :
    L ≤ ScaledMaxPlus.compressionBudget (n*n) C.nonlinearGates.card :=
  saturated_assignment_lower_bound n q L C maxOnly
    (matrix_saturation_of_integral_gap n q (fun w => eval C w C.output) ε small gap approx integral)
    lower

/-- A calibrated one-sided overestimate has the full linear gap on the negative side. -/
theorem calibrated_assignment_lower_bound (n q L : ℕ)
    (C : AffineMonotone.Circuit (Input n 1) s) (maxOnly : MaxOnly C) (ε : ℝ)
    (gap : ε < (n : ℝ)-(q : ℝ)) (peak : baseline C C.output = (n : ℝ))
    (majorant : ∀ x P, score (inputWeights (matrixWires n 1) x) P ≤
      eval C (inputWeights (matrixWires n 1) x) C.output)
    (approx : Approximates n 1 (fun w => eval C w C.output) ε)
    (lower : AssignmentLower n q L) :
    L ≤ ScaledMaxPlus.compressionBudget (n*n) C.nonlinearGates.card :=
  saturated_assignment_lower_bound n q L C maxOnly
    (matrix_saturation_of_calibrated_majorant n q (fun w => eval C w C.output) ε
      gap (eval_monotone C C.output) peak majorant approx) lower

end PEqualNP.ResolutionCover.Saturation

namespace PEqualNP.ResolutionCover.SparseAssignment

open PEqualNP.Outside.L_meta_61145 (Triple Switch NoShort switch_exists)
open PEqualNP.ProofComplexity (Satisfiable)
open PerfectCover (perfectCNF incident)
open Assignment (Input specializeAffine specializeAffine_eval specializeAffine_output
  specializeAffine_maxOnly specializeAffine_nonlinearGates)
open AffineMonotone (Circuit MaxOnly eval)

variable {h z s : ℕ}

/-- Exact binary optimization on the switch board inherits the assignment lower bound. -/
theorem assignment_board_exact_maxima_lower (hz : 0 < z) (K : Switch h z)
    (n q L : ℕ) (gap : q < n) (C : Circuit ↥(assignmentBoard hz K n) s)
    (maxOnly : MaxOnly C)
    (approx : BinaryWeights.Approximates (assignmentBoard hz K n) (fun w => eval C w C.output) 0)
    (lower : Saturation.AssignmentLower n q L) :
    L ≤ ScaledMaxPlus.compressionBudget (n*n) C.nonlinearGates.card := by
  let σ := assignmentProjection hz K n
  let D := specializeAffine C σ
  have same (w : Input n 1 → ℝ) :
      eval D w D.output = eval C (fun v => (σ v).elim id w) C.output := by
    simpa only [D, specializeAffine_output] using specializeAffine_eval C σ w C.output
  have exactD : Assignment.Approximates n 1 (fun w => eval D w D.output) 0 := by
    rw [funext same]
    exact assignment_approximates_of_board hz K n (fun w => eval C w C.output) 0 approx
  have bound := Saturation.exact_assignment_lower_bound n q L gap D
    (specializeAffine_maxOnly C σ maxOnly) exactD lower
  simpa only [D, specializeAffine_nonlinearGates] using bound

private theorem assignment_board_satisfiable (hz : 0 < z) (K : Switch h z) (n : ℕ) :
    Satisfiable (perfectCNF (assignmentBoard hz K n)) := by
  classical
  let B := assignmentBoard hz K n
  let W := (assignmentCoverEquiv hz K n).symm (Equiv.refl (Fin n))
  apply (PerfectCover.perfectCNF_satisfiable_iff B).mpr
  refine ⟨W.val, W.property.1, ?_⟩
  intro i j
  by_cases found : incident B (i,j)
  · rw [ite_eq_left found]
    obtain ⟨t, member, label⟩ := found
    have range := (assignment_board_geometry hz K n).2.2.1 t member i
    change t i = j at label
    have upper : j < n+3*z*(n*n) := label ▸ range
    have active := (fullMenu_isActive i j).mpr upper
    have same : degreeFiber W.val i j =
        @Finset.filter Triple (fun t => t i = j) (fun _ => Classical.propDecidable _) W.val := by
      ext t
      simp only [degreeFiber, Finset.mem_filter]
    rw [same]
    simpa only [ite_eq_left active] using W.property.2 i j
  · rw [ite_eq_right found]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro t member
    obtain ⟨inCover, label⟩ := mem_degreeFiber.mp member
    exact found ⟨t, W.property.1 inCover, label⟩

/-- For fixed incidence girth, the lower bound transfers to satisfiable
degree-three boards with quadratically many triples. -/
theorem degree_three_exact_saturation_family (h n q L : ℕ) (hTwo : 2 ≤ h)
    (gap : q < n) (lower : Saturation.AssignmentLower n q L) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∃ B : Finset Triple,
      B.card ≤ (48*2^h+1)*n^2 ∧ NoShort h B ∧
      (∀ i j, (B.filter (fun r => r i = j)).card ≤ 3) ∧
      Satisfiable (perfectCNF B) ∧
      ∀ (s : ℕ) (C : Circuit ↥B s), MaxOnly C →
        BinaryWeights.Approximates B (fun w => eval C w C.output) 0 →
        L ≤ ScaledMaxPlus.compressionBudget (n*n) C.nonlinearGates.card := by
  classical
  obtain ⟨z, hz, cap, ⟨K⟩⟩ := switch_exists h hTwo
  let B := assignmentBoard hz K n
  obtain ⟨card, girth, _, degree⟩ := assignment_board_geometry hz K n
  have size : B.card ≤ (48*2^h+1)*n^2 := by
    rw [show B.card = (6*z+1)*(n*n) from card, pow_two]
    exact Nat.mul_le_mul_right _ (by omega)
  exact ⟨B, size, girth, degree, assignment_board_satisfiable hz K n, fun _ C maxOnly approx =>
    assignment_board_exact_maxima_lower hz K n q L gap C maxOnly approx lower⟩

end PEqualNP.ResolutionCover.SparseAssignment
