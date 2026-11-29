import RobustAssignmentCuts

/-!
# Binary compression with disjoint affine supports

Cut a circuit at its maximum gates. The affine form on the resulting
coordinates depends positively only on pairwise disjoint raw variable
supports. Compile a form by appending its bias and then one binary
weighted addition for each positive term. The old signals retain their
values and supports. This allows the compressor to process the maxima
in order and to end with one more affine form.

With `d` inputs and `a` maxima, the resulting circuit has at most
`2*(a+1)*(d+a+1)` total gates. It agrees with the original circuit
on every real input. The assignment size bound then depends on the
original maximum count even when the affine sums have arbitrary fan-in.

For binary assignment of order `n=512*t`, at additive error at most
`15*n/8192` the number `a` of maxima satisfies
`2^(8*t) ≤ 2*(n+1)*(n^2+1)*(a+1)`.
At additive error at most `n/4096`, the exponent is `41*t`.
-/

namespace PEqualNP.ResolutionCover.Assignment

open AffineMonotone (Circuit MaxOnly child)

variable {V : Type} {s : ℕ}

/-- Every pair of positive summands of an affine gate uses disjoint raw variables. -/
def RawAffineDisjoint (C : Circuit V s) : Prop :=
  ∀ (g : Fin s) bias (a : Fin g.val → ℝ) (nn : ∀ i, 0 ≤ a i),
    C.gates g = .affine bias a nn → ∀ i j, i ≠ j → 0 < a i → 0 < a j →
      Disjoint (rawVariableSupport C (child g i)) (rawVariableSupport C (child g j))

/-- The binary affine model used by the assignment lower bound. -/
structure BinaryDisjointMax (C : Circuit V s) : Prop where
  maxOnly : MaxOnly C
  arity : ∀ (g : Fin s) bias (a : Fin g.val → ℝ) (nn : ∀ i, 0 ≤ a i),
    C.gates g = .affine bias a nn →
      ((Finset.univ : Finset (Fin g.val)).filter (fun i => 0 < a i)).card ≤ 2
  disjoint : RawAffineDisjoint C

theorem BinaryDisjointMax.policy (C : Circuit V s) (shape : BinaryDisjointMax C)
    (p : MaxPolicy C) : PolicyDisjointBinary C p :=
  policyDisjointBinary_of_raw_supports C p shape.arity shape.disjoint

end PEqualNP.ResolutionCover.Assignment

namespace PEqualNP.ResolutionCover.Assignment

open scoped BigOperators
open AffineMonotone (Circuit CutInputs child child_lt cutCoeff cutCoeff_nonneg)

variable {V : Type} {s : ℕ}

/-- The original raw support represented by one coordinate of an affine cut. -/
def cutInputSupport (C : Circuit V s) (u : CutInputs C) : Set V :=
  match u with
  | .inl i => {i}
  | .inr h => rawVariableSupport C h.val

private theorem input_cut_positive (C : Circuit V s) (g : Fin s) (i : V)
    (gate : C.gates g = .input i) (u : CutInputs C) (positive : 0 < cutCoeff C g u) :
    u = .inl i := by
  classical
  rw [cutCoeff, gate] at positive
  change 0 < @ite ℝ (u = Sum.inl i) (Classical.propDecidable _) 1 0 at positive
  by_contra different
  simp [different] at positive

private theorem nonlinear_cut_positive (C : Circuit V s) (g : Fin s)
    {f : ℝ × ℝ → ℝ} {mono : Monotone f} {l r : Fin g.val}
    (gate : C.gates g = .nonlinear f mono l r) (u : CutInputs C) (positive : 0 < cutCoeff C g u) :
    ∃ h : ↥C.nonlinearGates, u = .inr h ∧ h.val = g := by
  rw [cutCoeff, gate] at positive
  cases u with
  | inl i =>
    change (0 : ℝ) < 0 at positive
    exact (lt_irrefl _ positive).elim
  | inr h =>
    change 0 < (if h.val = g then (1 : ℝ) else 0) at positive
    by_cases same : h.val = g
    · exact ⟨h, rfl, same⟩
    · simp [same] at positive

private theorem affine_cut_positive_child (C : Circuit V s) (g : Fin s)
    {bias : ℝ} {a : Fin g.val → ℝ} {nn : ∀ j, 0 ≤ a j}
    (gate : C.gates g = .affine bias a nn) (u : CutInputs C) (positive : 0 < cutCoeff C g u) :
    ∃ j : Fin g.val, 0 < a j ∧ 0 < cutCoeff C (child g j) u := by
  rw [cutCoeff, gate] at positive
  have sumPositive : 0 < ∑ j : Fin g.val, a j * cutCoeff C (child g j) u := positive
  obtain ⟨j, _, termPositive⟩ := (Finset.sum_pos_iff_of_nonneg
    (fun j _ => mul_nonneg (nn j) (cutCoeff_nonneg C (child g j) u))).mp sumPositive
  exact ⟨j, pos_of_mul_pos_left termPositive (cutCoeff_nonneg C (child g j) u),
    pos_of_mul_pos_right termPositive (nn j)⟩

theorem cutInputSupport_subset (C : Circuit V s) (g : Fin s) (u : CutInputs C)
    (positive : 0 < cutCoeff C g u) : cutInputSupport C u ⊆ rawVariableSupport C g := by
  cases gate : C.gates g with
  | input i =>
    rw [input_cut_positive C g i gate u positive, rawVariableSupport, gate]
    exact Set.Subset.rfl
  | affine bias a nn =>
    obtain ⟨j, active, childPositive⟩ := affine_cut_positive_child C g gate u positive
    intro v member
    rw [rawVariableSupport, gate]
    exact ⟨j, active, cutInputSupport_subset C (child g j) u childPositive member⟩
  | nonlinear f mono l r =>
    obtain ⟨h, rfl, same⟩ := nonlinear_cut_positive C g gate u positive
    change rawVariableSupport C h.val ⊆ rawVariableSupport C g
    rw [same]
termination_by g.val
decreasing_by exact child_lt _ _

/-- At an affine cut of a raw-disjoint circuit, distinct positive coordinates
represent disjoint raw variable sets even after compression. -/
theorem cutInputSupport_disjoint (C : Circuit V s) (hDisjoint : RawAffineDisjoint C)
    (g : Fin s) (u v : CutInputs C) (ne : u ≠ v) (posU : 0 < cutCoeff C g u)
    (posV : 0 < cutCoeff C g v) : Disjoint (cutInputSupport C u) (cutInputSupport C v) := by
  cases gate : C.gates g with
  | input i =>
    exact (ne ((input_cut_positive C g i gate u posU).trans (input_cut_positive C g i gate v posV).symm)).elim
  | nonlinear f mono l r =>
    obtain ⟨h, hu, hg⟩ := nonlinear_cut_positive C g gate u posU
    obtain ⟨k, kv, kg⟩ := nonlinear_cut_positive C g gate v posV
    have same : h = k := Subtype.ext (hg.trans kg.symm)
    exact (ne (hu.trans ((congrArg Sum.inr same).trans kv.symm))).elim
  | affine bias a nn =>
    obtain ⟨i, ai, pi⟩ := affine_cut_positive_child C g gate u posU
    obtain ⟨j, aj, pj⟩ := affine_cut_positive_child C g gate v posV
    by_cases same : i = j
    · subst j
      exact cutInputSupport_disjoint C hDisjoint (child g i) u v ne pi pj
    · exact Disjoint.mono (cutInputSupport_subset C (child g i) u pi)
        (cutInputSupport_subset C (child g j) v pj) (hDisjoint g bias a nn gate i j same ai aj)
termination_by g.val
decreasing_by exact child_lt _ _

end PEqualNP.ResolutionCover.Assignment

namespace PEqualNP.ResolutionCover.Assignment

open scoped BigOperators
open AffineMonotone (Circuit Gate child child_lt eval)

variable {V U : Type} {t : ℕ}

private def appendGate (D : Circuit V t) (op : Gate V t) : Circuit V (t+1) where
  gates := Fin.lastCases (motive := fun g => Gate V g.val) op D.gates
  output := Fin.last t

private abbrev priorWire (t : ℕ) : Fin t ↪ Fin (t+1) := ⟨Fin.castSucc, Fin.castSucc_injective t⟩

private theorem appendGate_previous (D : Circuit V t) (op : Gate V t) (g : Fin t) :
    (appendGate D op).gates g.castSucc = D.gates g := by
  simp [appendGate]

private theorem appendGate_last (D : Circuit V t) (op : Gate V t) :
    (appendGate D op).gates (Fin.last t) = op := by
  simp [appendGate]

private theorem appendGate_eval_previous (D : Circuit V t) (op : Gate V t) (w : V → ℝ) (g : Fin t) :
    eval (appendGate D op) w g.castSucc = eval D w g := by
  conv_lhs => rw [eval, appendGate_previous]
  conv_rhs => rw [eval]
  cases D.gates g with
  | input _ => rfl
  | affine bias a nn =>
    change bias + (∑ i : Fin g.val, a i * eval (appendGate D op) w (child g i).castSucc) = _
    have keep (i : Fin g.val) := appendGate_eval_previous D op w (child g i)
    simp only [keep]
  | nonlinear f mono l r =>
    change f (eval (appendGate D op) w (child g l).castSucc,
      eval (appendGate D op) w (child g r).castSucc) = _
    rw [appendGate_eval_previous D op w (child g l), appendGate_eval_previous D op w (child g r)]
termination_by g.val
decreasing_by all_goals exact child_lt _ _

private theorem appendGate_support_previous (D : Circuit V t) (op : Gate V t) (g : Fin t) :
    rawVariableSupport (appendGate D op) g.castSucc = rawVariableSupport D g := by
  conv_lhs => rw [rawVariableSupport, appendGate_previous]
  conv_rhs => rw [rawVariableSupport]
  cases D.gates g with
  | input _ => rfl
  | affine bias a nn =>
    change {v | ∃ i : Fin g.val, 0 < a i ∧
      v ∈ rawVariableSupport (appendGate D op) (child g i).castSucc} = _
    have keep (i : Fin g.val) := appendGate_support_previous D op (child g i)
    simp only [keep]
  | nonlinear f mono l r =>
    change rawVariableSupport (appendGate D op) (child g l).castSucc ∪
      rawVariableSupport (appendGate D op) (child g r).castSucc = _
    rw [appendGate_support_previous D op (child g l), appendGate_support_previous D op (child g r)]
termination_by g.val
decreasing_by all_goals exact child_lt _ _

private theorem appendGate_eval_last (D : Circuit V t) (op : Gate V t) (w : V → ℝ) :
    eval (appendGate D op) w (appendGate D op).output = match op with
      | .input v => w v
      | .affine bias a _ => bias + ∑ i, a i * eval D w i
      | .nonlinear f _ l r => f (eval D w l, eval D w r) := by
  change eval (appendGate D op) w (Fin.last t) = _
  rw [eval, appendGate_last]
  cases op with
  | input _ => rfl
  | affine bias a nn =>
    change bias + (∑ i : Fin t, a i * eval (appendGate D (.affine bias a nn)) w i.castSucc) = _
    simp only [appendGate_eval_previous]
  | nonlinear f mono l r =>
    change f (eval (appendGate D (.nonlinear f mono l r)) w l.castSucc,
      eval (appendGate D (.nonlinear f mono l r)) w r.castSucc) = _
    rw [appendGate_eval_previous, appendGate_eval_previous]

private theorem appendGate_support_last (D : Circuit V t) (op : Gate V t) :
    rawVariableSupport (appendGate D op) (appendGate D op).output = match op with
      | .input v => {v}
      | .affine _ a _ => {v | ∃ i, 0 < a i ∧ v ∈ rawVariableSupport D i}
      | .nonlinear _ _ l r => rawVariableSupport D l ∪ rawVariableSupport D r := by
  change rawVariableSupport (appendGate D op) (Fin.last t) = _
  rw [rawVariableSupport, appendGate_last]
  cases op with
  | input _ => rfl
  | affine bias a nn =>
    change {v | ∃ i : Fin t, 0 < a i ∧
      v ∈ rawVariableSupport (appendGate D (.affine bias a nn)) i.castSucc} = _
    simp only [appendGate_support_previous]
  | nonlinear f mono l r =>
    change rawVariableSupport (appendGate D (.nonlinear f mono l r)) l.castSucc ∪
      rawVariableSupport (appendGate D (.nonlinear f mono l r)) r.castSucc = _
    rw [appendGate_support_previous, appendGate_support_previous]

private theorem appendGate_shape (D : Circuit V t) (shape : BinaryDisjointMax D) (op : Gate V t)
    (newMax : ∀ f mono (l r : Fin t), op = .nonlinear f mono l r →
      ∀ z : ℝ × ℝ, f z = max z.1 z.2)
    (newArity : ∀ bias a nn, op = .affine bias a nn →
      (Finset.univ.filter (fun i => 0 < a i)).card ≤ 2)
    (newDisjoint : ∀ bias a nn, op = .affine bias a nn → ∀ i j, i ≠ j → 0 < a i → 0 < a j →
      Disjoint (rawVariableSupport D i) (rawVariableSupport D j)) :
    BinaryDisjointMax (appendGate D op) := by
  refine ⟨?_, ?_, ?_⟩
  · intro g
    refine Fin.lastCases ?_ ?_ g
    · intro f mono l r gate
      rw [appendGate_last] at gate
      exact newMax f mono l r gate
    · intro g f mono l r gate
      rw [appendGate_previous] at gate
      exact shape.maxOnly g f mono l r gate
  · intro g
    refine Fin.lastCases ?_ ?_ g
    · intro bias a nn gate
      rw [appendGate_last] at gate
      exact newArity bias a nn gate
    · intro g bias a nn gate
      rw [appendGate_previous] at gate
      exact shape.arity g bias a nn gate
  · intro g
    refine Fin.lastCases ?_ ?_ g
    · intro bias a nn gate i j different hi hj
      rw [appendGate_last] at gate
      change Disjoint (rawVariableSupport (appendGate D op) i.castSucc)
        (rawVariableSupport (appendGate D op) j.castSucc)
      rw [appendGate_support_previous, appendGate_support_previous]
      exact newDisjoint bias a nn gate i j different hi hj
    · intro g bias a nn gate i j different hi hj
      rw [appendGate_previous] at gate
      change Disjoint (rawVariableSupport (appendGate D op) (child g i).castSucc)
        (rawVariableSupport (appendGate D op) (child g j).castSucc)
      rw [appendGate_support_previous, appendGate_support_previous]
      exact shape.disjoint g bias a nn gate i j different hi hj

theorem appendDisjointMaximum (D : Circuit V t) (shape : BinaryDisjointMax D) (l r : Fin t) :
    ∃ (E : Circuit V (t+1)) (lift : Fin t ↪ Fin (t+1)), BinaryDisjointMax E ∧
      (∀ g, (lift g).val < E.output.val) ∧
      (∀ w g, eval E w (lift g) = eval D w g) ∧
      (∀ g, rawVariableSupport E (lift g) = rawVariableSupport D g) ∧
      (∀ w, eval E w E.output = max (eval D w l) (eval D w r)) ∧
      rawVariableSupport E E.output = rawVariableSupport D l ∪ rawVariableSupport D r := by
  let op : Gate V t := .nonlinear (fun p => max p.1 p.2) (fun _ _ h => max_le_max h.1 h.2) l r
  refine ⟨appendGate D op, priorWire t, ?_, fun g => g.isLt, appendGate_eval_previous D op,
    appendGate_support_previous D op, appendGate_eval_last D op, appendGate_support_last D op⟩
  apply appendGate_shape D shape op
  · intro f mono l' r' gate z
    exact congrFun (Gate.nonlinear.inj gate).1.symm z
  · intro bias a nn gate
    simp [op] at gate
  · intro bias a nn gate
    simp [op] at gate

private theorem append_affine_shape (D : Circuit V t) (shape : BinaryDisjointMax D) (bias : ℝ)
    (a : Fin t → ℝ) (nn : ∀ i, 0 ≤ a i)
    (arity : (Finset.univ.filter (fun i => 0 < a i)).card ≤ 2)
    (apart : ∀ i j, i ≠ j → 0 < a i → 0 < a j →
      Disjoint (rawVariableSupport D i) (rawVariableSupport D j)) :
    BinaryDisjointMax (appendGate D (.affine bias a nn)) := by
  apply appendGate_shape D shape
  · intro f mono l r gate
    cases gate
  · intro b coeff nonneg gate
    cases gate
    exact arity
  · intro b coeff nonneg gate
    cases gate
    exact apart

private noncomputable def pairWeight (l r : Fin t) (a : ℝ) (i : Fin t) : ℝ :=
  (if i = l then 1 else 0) + (if i = r then a else 0)

private theorem pairWeight_nonneg (l r : Fin t) {a : ℝ} (nonneg : 0 ≤ a) (i : Fin t) :
    0 ≤ pairWeight l r a i := by
  unfold pairWeight
  refine add_nonneg ?_ ?_ <;> split <;> linarith

private theorem pairWeight_active {l r : Fin t} {a : ℝ} {i : Fin t}
    (active : 0 < pairWeight l r a i) : i = l ∨ i = r := by
  by_contra! neither
  simp [pairWeight, neither.1, neither.2] at active

private theorem pairWeight_eval (l r : Fin t) (a : ℝ) (F : Fin t → ℝ) :
    (∑ i, pairWeight l r a i * F i) = F l + a * F r := by
  simp [pairWeight, add_mul, Finset.sum_add_distrib, ite_mul]

private theorem appendDisjointAffineOn (D : Circuit V t) (shape : BinaryDisjointMax D)
    (read : U → Fin t) (bias : ℝ) (a : U → ℝ) (nonneg : ∀ u, 0 ≤ a u) (S : Finset U)
    (active : ∀ u ∈ S, 0 < a u)
    (apart : ∀ u v, u ≠ v → 0 < a u → 0 < a v →
      Disjoint (rawVariableSupport D (read u)) (rawVariableSupport D (read v))) :
    ∃ (t' : ℕ) (E : Circuit V t') (lift : Fin t ↪ Fin t'), t' ≤ t + S.card + 1 ∧
      BinaryDisjointMax E ∧ (∀ g, (lift g).val < E.output.val) ∧
      (∀ w g, eval E w (lift g) = eval D w g) ∧
      (∀ g, rawVariableSupport E (lift g) = rawVariableSupport D g) ∧
      (∀ w, eval E w E.output = bias + ∑ u ∈ S, a u * eval D w (read u)) ∧
      rawVariableSupport E E.output ⊆ {v | ∃ u ∈ S, v ∈ rawVariableSupport D (read u)} := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    let zero : Fin t → ℝ := fun _ => 0
    let nn : ∀ i, 0 ≤ zero i := fun _ => le_rfl
    let op : Gate V t := .affine bias zero nn
    refine ⟨t+1, appendGate D op, priorWire t, by simp, ?_, fun g => g.isLt,
      appendGate_eval_previous D op, appendGate_support_previous D op, ?_, ?_⟩
    · exact append_affine_shape D shape bias zero nn (by simp [zero]) (by
        intro i j different hi hj
        exact (lt_irrefl (0 : ℝ) hi).elim)
    · intro w
      simpa [op, zero] using appendGate_eval_last D op w
    · rw [appendGate_support_last]
      intro v hv
      obtain ⟨i, hi, _⟩ := hv
      exact (lt_irrefl (0 : ℝ) hi).elim
  | @insert u S absent ih =>
    have hu : 0 < a u := active u (Finset.mem_insert_self _ _)
    obtain ⟨t', E, lift, size, form, _, keepEval, keepSupport, value, supported⟩ :=
      ih (fun j hj => active j (Finset.mem_insert_of_mem hj))
    let l := E.output
    let r := lift (read u)
    let coeff := pairWeight l r (a u)
    let nn := pairWeight_nonneg l r (nonneg u)
    let op : Gate V t' := .affine 0 coeff nn
    have separated : Disjoint (rawVariableSupport E l) (rawVariableSupport E r) := by
      change Disjoint (rawVariableSupport E E.output) (rawVariableSupport E (lift (read u)))
      rw [keepSupport]
      apply Set.disjoint_left.mpr
      intro v here there
      obtain ⟨j, hj, seen⟩ := supported here
      have different : j ≠ u := fun eq => absent (eq ▸ hj)
      exact (Set.disjoint_left.mp (apart j u different (active j (Finset.mem_insert_of_mem hj)) hu))
        seen there
    have arity : (Finset.univ.filter (fun i => 0 < coeff i)).card ≤ 2 := by
      calc
        _ ≤ ({l, r} : Finset (Fin t')).card := Finset.card_le_card (by
          intro i hi
          simpa only [Finset.mem_insert, Finset.mem_singleton] using
            (pairWeight_active (Finset.mem_filter.mp hi).2))
        _ ≤ 2 := by simpa only [Finset.card_singleton] using Finset.card_insert_le l ({r} : Finset (Fin t'))
    have disjoint (i j : Fin t') (different : i ≠ j) (hi : 0 < coeff i) (hj : 0 < coeff j) :
        Disjoint (rawVariableSupport E i) (rawVariableSupport E j) := by
      rcases pairWeight_active hi with rfl | rfl <;> rcases pairWeight_active hj with rfl | rfl
      · exact (different rfl).elim
      · exact separated
      · exact separated.symm
      · exact (different rfl).elim
    refine ⟨t'+1, appendGate E op, lift.trans (priorWire t'), ?_,
      append_affine_shape E form 0 coeff nn arity disjoint, fun g => (lift g).isLt, ?_, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem absent]
      omega
    · intro w g
      exact (appendGate_eval_previous E op w (lift g)).trans (keepEval w g)
    · intro g
      exact (appendGate_support_previous E op (lift g)).trans (keepSupport g)
    · intro w
      calc
        _ = eval E w l + a u * eval E w r := by
          rw [appendGate_eval_last]
          change 0 + (∑ i, pairWeight l r (a u) i * eval E w i) = _
          rw [zero_add, pairWeight_eval]
        _ = _ := by
          change eval E w E.output + a u * eval E w (lift (read u)) = _
          rw [value w, keepEval w (read u), Finset.sum_insert absent]
          ring
    · rw [appendGate_support_last]
      intro v hv
      obtain ⟨i, hi, seen⟩ := hv
      rcases pairWeight_active hi with rfl | rfl
      · obtain ⟨j, hj, found⟩ := supported seen
        exact ⟨j, Finset.mem_insert_of_mem hj, found⟩
      · exact ⟨u, Finset.mem_insert_self _ _, (keepSupport (read u)) ▸ seen⟩

theorem appendDisjointAffine [Fintype U] (D : Circuit V t) (shape : BinaryDisjointMax D)
    (read : U → Fin t) (bias : ℝ) (a : U → ℝ) (nonneg : ∀ u, 0 ≤ a u)
    (apart : ∀ u v, u ≠ v → 0 < a u → 0 < a v →
      Disjoint (rawVariableSupport D (read u)) (rawVariableSupport D (read v))) :
    ∃ (t' : ℕ) (E : Circuit V t') (lift : Fin t ↪ Fin t'), t' ≤ t + Fintype.card U + 1 ∧
      BinaryDisjointMax E ∧ (∀ g, (lift g).val < E.output.val) ∧
      (∀ w g, eval E w (lift g) = eval D w g) ∧
      (∀ g, rawVariableSupport E (lift g) = rawVariableSupport D g) ∧
      (∀ w, eval E w E.output = bias + ∑ u, a u * eval D w (read u)) ∧
      rawVariableSupport E E.output ⊆ {v | ∃ u, 0 < a u ∧ v ∈ rawVariableSupport D (read u)} := by
  classical
  let S := Finset.univ.filter (fun u => 0 < a u)
  have active (u : U) (hu : u ∈ S) : 0 < a u := (Finset.mem_filter.mp hu).2
  obtain ⟨t', E, lift, size, form, earlier, keepEval, keepSupport, value, supported⟩ :=
    appendDisjointAffineOn D shape read bias a nonneg S active apart
  have small : S.card ≤ Fintype.card U := Finset.card_le_univ S
  refine ⟨t', E, lift, by omega, form, earlier, keepEval, keepSupport, ?_, ?_⟩
  · intro w
    rw [value]
    congr 1
    apply Finset.sum_subset (Finset.subset_univ S)
    intro u _ absent
    have zero : a u = 0 := le_antisymm (le_of_not_gt fun positive =>
      absent (Finset.mem_filter.mpr ⟨Finset.mem_univ _, positive⟩)) (nonneg u)
    simp [zero]
  · intro v hv
    obtain ⟨u, hu, seen⟩ := supported hv
    exact ⟨u, active u hu, seen⟩

end PEqualNP.ResolutionCover.Assignment

namespace PEqualNP.ResolutionCover.Assignment

open scoped BigOperators
open AffineMonotone (Circuit Gate CutInputs MaxOnly child child_lt eval cutBias cutCoeff
  cutCoeff_nonneg cutAffine_eq_of_known eval_max_of_gate)

variable {V : Type} {s t : ℕ}

private noncomputable def initialCircuit (V : Type) [Fintype V] :
    Circuit V (Fintype.card V + 1) where
  gates := Fin.lastCases (motive := fun g => Gate V g.val)
    (.affine 0 (fun _ => 0) (fun _ => le_rfl))
    (fun i => .input ((Fintype.equivFin V).symm i))
  output := Fin.last (Fintype.card V)

private noncomputable def initialInput (V : Type) [Fintype V]
    (v : V) : Fin (Fintype.card V + 1) :=
  (Fintype.equivFin V v).castSucc

private theorem initialInput_gate (V : Type) [Fintype V] (v : V) :
    (initialCircuit V).gates (initialInput V v) = .input v := by
  simp [initialCircuit, initialInput]

private theorem initial_shape (V : Type) [Fintype V] :
    BinaryDisjointMax (initialCircuit V) := by
  refine ⟨?_, ?_, ?_⟩
  · intro g
    refine Fin.lastCases ?_ ?_ g
    · intro f mono l r gate
      simp [initialCircuit] at gate
    · intro i f mono l r gate
      simp [initialCircuit] at gate
  · intro g
    refine Fin.lastCases ?_ ?_ g
    · intro bias a nn gate
      simp only [initialCircuit, Fin.lastCases_last] at gate
      cases gate
      simp
    · intro i bias a nn gate
      simp [initialCircuit] at gate
  · intro g
    refine Fin.lastCases ?_ ?_ g
    · intro bias a nn gate i j distinct posI posJ
      simp only [initialCircuit, Fin.lastCases_last] at gate
      cases gate
      exact (lt_irrefl 0 posI).elim
    · intro k bias a nn gate i j distinct posI posJ
      simp [initialCircuit] at gate

private theorem initial_zero_support (V : Type) [Fintype V] :
    rawVariableSupport (initialCircuit V) (initialCircuit V).output = ∅ := by
  rw [rawVariableSupport]
  simp [initialCircuit]

private def countNonlinearBefore (C : Circuit V s) (j : ℕ) : ℕ :=
  (C.nonlinearGates.filter (fun g => g.val < j)).card

private theorem countNonlinearBefore_zero (C : Circuit V s) : countNonlinearBefore C 0 = 0 := by
  simp [countNonlinearBefore]

private theorem countNonlinearBefore_full (C : Circuit V s) :
    countNonlinearBefore C s = C.nonlinearGates.card := by
  simp [countNonlinearBefore]

private theorem countNonlinearBefore_step (C : Circuit V s) (g : Fin s) :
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

/-- A compilation prefix realizes its earlier nonlinear wires and
carries a support bound on every cut coordinate. -/
private structure RealizesCutInputs (C : Circuit V s) (j : ℕ) (D : Circuit V t)
    (read : CutInputs C → Fin t) : Prop where
  inputs : ∀ w v, eval D w (read (.inl v)) = w v
  nonlinear : ∀ w (m : ↥C.nonlinearGates), m.val.val < j →
    eval D w (read (.inr m)) = eval C w m.val
  support : ∀ u, rawVariableSupport D (read u) ⊆ cutInputSupport C u

private theorem RealizesCutInputs.lift {j t' : ℕ} {C : Circuit V s}
    {D : Circuit V t} {E : Circuit V t'} {read : CutInputs C → Fin t}
    (known : RealizesCutInputs C j D read) (embed : Fin t → Fin t')
    (keep : ∀ w g, eval E w (embed g) = eval D w g)
    (keepSupport : ∀ g, rawVariableSupport E (embed g) = rawVariableSupport D g) :
    RealizesCutInputs C j E (embed ∘ read) := by
  refine ⟨fun w v => (keep w _).trans (known.inputs w v), ?_, ?_⟩
  · intro w m before
    exact (keep w _).trans (known.nonlinear w m before)
  · intro u
    change rawVariableSupport E (embed (read u)) ⊆ cutInputSupport C u
    rw [keepSupport]
    exact known.support u

private theorem initialCutInputs [Fintype V] (C : Circuit V s) :
    RealizesCutInputs C 0 (initialCircuit V)
      (Sum.elim (initialInput V) (fun _ => (initialCircuit V).output)) := by
  refine ⟨?_, fun _ _ before => (Nat.not_lt_zero _ before).elim, ?_⟩
  · intro w v
    change eval (initialCircuit V) w (initialInput V v) = w v
    rw [eval, initialInput_gate]
  · intro u
    cases u with
    | inl v =>
      change rawVariableSupport (initialCircuit V) (initialInput V v) ⊆ {v}
      rw [rawVariableSupport, initialInput_gate]
    | inr m =>
      change rawVariableSupport (initialCircuit V) (initialCircuit V).output ⊆ cutInputSupport C (.inr m)
      rw [initial_zero_support]
      exact Set.empty_subset _

private theorem appendCutForm [Fintype V] (C : Circuit V s) (sourceDisjoint : RawAffineDisjoint C)
    (j : ℕ) (D : Circuit V t) (shape : BinaryDisjointMax D)
    (read : CutInputs C → Fin t) (known : RealizesCutInputs C j D read)
    (g : Fin s) (before : g.val < j) :
    ∃ (t' : ℕ) (E : Circuit V t') (lift : Fin t ↪ Fin t'),
      t' ≤ t + Fintype.card (CutInputs C) + 1 ∧ BinaryDisjointMax E ∧
      (∀ w p, eval E w (lift p) = eval D w p) ∧
      (∀ p, rawVariableSupport E (lift p) = rawVariableSupport D p) ∧
      RealizesCutInputs C j E (lift ∘ read) ∧
      (∀ w, eval E w E.output = eval C w g) ∧
      rawVariableSupport E E.output ⊆ rawVariableSupport C g := by
  have apart (u v : CutInputs C) (different : u ≠ v)
      (posU : 0 < cutCoeff C g u) (posV : 0 < cutCoeff C g v) :
      Disjoint (rawVariableSupport D (read u)) (rawVariableSupport D (read v)) :=
    (cutInputSupport_disjoint C sourceDisjoint g u v different posU posV).mono
      (known.support u) (known.support v)
  obtain ⟨t', E, lift, size, shape', _, keep, keepSupport, value, support⟩ :=
    appendDisjointAffine D shape read (cutBias C g) (cutCoeff C g) (cutCoeff_nonneg C g) apart
  refine ⟨t', E, lift, size, shape', keep, keepSupport, known.lift lift keep keepSupport, ?_, ?_⟩
  · intro w
    rw [value]
    exact cutAffine_eq_of_known C g w (fun u => eval D w (read u)) (known.inputs w)
      (fun m earlier => known.nonlinear w m (earlier.trans_lt before))
  · intro v mem
    obtain ⟨u, positive, inner⟩ := support mem
    exact cutInputSupport_subset C g u positive (known.support u inner)

private theorem advanceAtMaximum [Fintype V] (C : Circuit V s) (maxOnly : MaxOnly C)
    (sourceDisjoint : RawAffineDisjoint C)
    (g : Fin s) (f : ℝ × ℝ → ℝ) (mono : Monotone f) (l r : Fin g.val)
    (gate : C.gates g = .nonlinear f mono l r)
    (D : Circuit V t) (shape : BinaryDisjointMax D)
    (read : CutInputs C → Fin t) (known : RealizesCutInputs C g.val D read) :
    ∃ (t' : ℕ) (E : Circuit V t') (read' : CutInputs C → Fin t'),
      t' ≤ t + (2 * (Fintype.card (CutInputs C) + 1) + 1) ∧ BinaryDisjointMax E ∧
      RealizesCutInputs C (g.val+1) E read' := by
  classical
  obtain ⟨tl, DL, liftL, sizeL, shapeL, _, _, knownL, valL, supL⟩ :=
    appendCutForm C sourceDisjoint g.val D shape read known (child g l) (child_lt _ _)
  obtain ⟨tr, DR, liftR, sizeR, shapeR, keepR, keepSupR, knownR, valR, supR⟩ :=
    appendCutForm C sourceDisjoint g.val DL shapeL (liftL ∘ read) knownL (child g r) (child_lt _ _)
  obtain ⟨E, liftM, shapeM, _, keepM, keepSupM, valM, supM⟩ :=
    appendDisjointMaximum DR shapeR (liftR DL.output) DR.output
  let reused (u : CutInputs C) := liftM (liftR (liftL (read u)))
  let read' : CutInputs C → Fin (tr + 1)
    | .inl v => reused (.inl v)
    | .inr m => if m.val = g then E.output else reused (.inr m)
  have old : RealizesCutInputs C g.val E reused := knownR.lift liftM keepM keepSupM
  have current (w : V → ℝ) : eval E w E.output = eval C w g := by
    rw [valM, keepR, valL, valR]
    exact (eval_max_of_gate C maxOnly w g gate).symm
  have currentSupport : rawVariableSupport E E.output ⊆ rawVariableSupport C g := by
    have source : rawVariableSupport C g =
        rawVariableSupport C (child g l) ∪ rawVariableSupport C (child g r) := by
      rw [rawVariableSupport, gate]
    rw [supM, keepSupR, source]
    exact Set.union_subset_union supL supR
  refine ⟨tr+1, E, read', by omega, shapeM, ?_⟩
  refine ⟨old.inputs, ?_, ?_⟩
  · intro w m before
    by_cases same : m.val = g
    · simpa only [read', ite_eq_left same, same] using current w
    · have diff : m.val.val ≠ g.val := fun eq => same (Fin.ext eq)
      simpa only [read', ite_eq_right same] using old.nonlinear w m (by omega)
  · intro u
    cases u with
    | inl v => exact old.support (.inl v)
    | inr m =>
      by_cases same : m.val = g
      · simpa only [read', ite_eq_left same, cutInputSupport, same] using currentSupport
      · simpa only [read', ite_eq_right same] using old.support (.inr m)

/-- Compress affine regions of a disjoint-support max circuit into binary
affine folds. The new size depends only on the input and maximum counts. -/
theorem compress_disjoint_max [Fintype V] (C : Circuit V s) (maxOnly : MaxOnly C)
    (disjoint : RawAffineDisjoint C) :
    ∃ (s' : ℕ) (D : Circuit V s'),
      s' ≤ ScaledMaxPlus.compressionBudget (Fintype.card V) C.nonlinearGates.card ∧
      BinaryDisjointMax D ∧ (∀ w, eval D w D.output = eval C w C.output) := by
  classical
  let q := Fintype.card (CutInputs C)
  let base := Fintype.card V + 1
  let cost := 2 * (q + 1) + 1
  have compiled (j : ℕ) : j ≤ s → ∃ (t : ℕ) (D : Circuit V t) (read : CutInputs C → Fin t),
      t ≤ base + cost * countNonlinearBefore C j ∧
      BinaryDisjointMax D ∧ RealizesCutInputs C j D read := by
    induction j with
    | zero =>
      intro _
      exact ⟨base, initialCircuit V, _, by simp [countNonlinearBefore_zero],
        initial_shape V, initialCutInputs C⟩
    | succ j ih =>
      intro within
      let g : Fin s := ⟨j, by omega⟩
      obtain ⟨t, D, read, size, shape, known⟩ := ih (by omega)
      have counts := countNonlinearBefore_step C g
      by_cases counted : g ∈ C.nonlinearGates
      · have nonlinear : ∃ (f : ℝ × ℝ → ℝ) (mono : Monotone f) (l r : Fin g.val),
            C.gates g = .nonlinear f mono l r := by
          have truth := (C.mem_nonlinearGates g).mp counted
          cases gate : C.gates g <;> simp [Circuit.isNonlinear, gate] at truth
          exact ⟨_, _, _, _, rfl⟩
        obtain ⟨f, mono, l, r, gate⟩ := nonlinear
        obtain ⟨t', E, read', advance, shape', ready⟩ :=
          advanceAtMaximum C maxOnly disjoint g f mono l r gate D shape read known
        have count : countNonlinearBefore C (j+1) = countNonlinearBefore C j + 1 := by
          simpa only [ite_eq_left counted, g] using counts
        refine ⟨t', E, read', ?_, shape', ready⟩
        rw [count, Nat.mul_add, Nat.mul_one]
        change t' ≤ t + cost at advance
        omega
      · have count : countNonlinearBefore C (j+1) = countNonlinearBefore C j := by
          simpa only [ite_eq_right counted, Nat.add_zero, g] using counts
        refine ⟨t, D, read, count.symm ▸ size, shape, ⟨known.inputs, ?_, known.support⟩⟩
        intro w m before
        have diff : m.val.val ≠ j := by
          intro eq
          exact counted ((show m.val = g from Fin.ext eq) ▸ m.property)
        exact known.nonlinear w m (by omega)
  obtain ⟨t, D, read, size, shape, known⟩ := compiled s le_rfl
  obtain ⟨t', E, _, appendSize, shape', _, _, _, value, _⟩ :=
    appendCutForm C disjoint s D shape read known C.output C.output.isLt
  refine ⟨t', E, ?_, shape', value⟩
  have total : t' ≤ base + cost * countNonlinearBefore C s + (q + 1) := by
    change t' ≤ t + q + 1 at appendSize
    omega
  rw [countNonlinearBefore_full] at total
  have budget : base + cost * C.nonlinearGates.card + (q + 1) =
      ScaledMaxPlus.compressionBudget (Fintype.card V) C.nonlinearGates.card := by
    simp only [base, cost, q, Fintype.card_sum, Fintype.card_coe, ScaledMaxPlus.compressionBudget]
    ring
  exact budget ▸ total

end PEqualNP.ResolutionCover.Assignment

namespace PEqualNP.ResolutionCover.Assignment

open AffineMonotone (Circuit MaxOnly eval)

variable {s : ℕ}

/-- The assignment lower bound after compressing all affine regions. -/
theorem compressed_disjoint_assignment_gate_bound (t r : ℕ) (positive : 0 < t)
    (sparse : r ≤ 4 * t) (C : Circuit (Input (512 * t) 1) s)
    (maxOnly : MaxOnly C) (disjoint : RawAffineDisjoint C) (ε : ℝ)
    (error_nonneg : 0 ≤ ε) (radius : 4 * ε + (t : ℝ) / 4 < (r : ℝ) + 1)
    (approx : Approximates (512 * t) 1 (fun w => eval C w C.output) ε) :
    2 ^ (104 * t - 22 * r) ≤ (512 * t + 1) * 2 * (C.nonlinearGates.card + 1) *
      ((512 * t) ^ 2 + C.nonlinearGates.card + 1) := by
  obtain ⟨s', D, size_bound, shape, semantics⟩ := compress_disjoint_max C maxOnly disjoint
  have approxD : Approximates (512 * t) 1 (fun w => eval D w D.output) ε := by
    rw [show (fun w => eval D w D.output) = (fun w => eval C w C.output) from funext semantics]
    exact approx
  have lower := disjoint_binary_assignment_gate_bound t r positive sparse D shape.maxOnly ε
    error_nonneg radius approxD (BinaryDisjointMax.policy D shape)
  have upper : s' ≤ 2 * (C.nonlinearGates.card + 1) *
      ((512 * t) ^ 2 + C.nonlinearGates.card + 1) := by
    simpa only [ScaledMaxPlus.compressionBudget, Input, Fintype.card_prod, Fintype.card_fin,
      one_mul, pow_two] using size_bound
  calc
    _ ≤ (512 * t + 1) * s' := lower
    _ ≤ (512 * t + 1) * (2 * (C.nonlinearGates.card + 1) *
        ((512 * t) ^ 2 + C.nonlinearGates.card + 1)) := Nat.mul_le_mul_left _ upper
    _ = _ := by simp only [mul_assoc]

private theorem assignment_maxima_of_square (n a k : ℕ)
    (bound : 2 ^ (2 * k) ≤ (n + 1) * 2 * (a + 1) * (n ^ 2 + a + 1)) :
    2 ^ k ≤ 2 * (n + 1) * (n ^ 2 + 1) * (a + 1) := by
  let factor := 2 * (n + 1) * (n ^ 2 + 1)
  have product : n ^ 2 + a + 1 ≤ (n ^ 2 + 1) * (a + 1) := by
    calc
      _ ≤ n ^ 2 + a + 1 + n ^ 2 * a := Nat.le_add_right _ _
      _ = _ := by ring
  have factor_pos : 0 < factor := by dsimp [factor]; positivity
  have factor_bound : factor ≤ factor * factor := by
    calc
      factor = factor * 1 := (mul_one _).symm
      _ ≤ factor * factor := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt factor_pos)
  have squared : (2 ^ k) ^ 2 ≤ (factor * (a + 1)) ^ 2 := by
    calc
      _ = 2 ^ (2 * k) := by rw [← pow_mul, Nat.mul_comm k 2]
      _ ≤ (n + 1) * 2 * (a + 1) * (n ^ 2 + a + 1) := bound
      _ ≤ (n + 1) * 2 * (a + 1) * ((n ^ 2 + 1) * (a + 1)) :=
        Nat.mul_le_mul_left _ product
      _ = factor * (a + 1) ^ 2 := by dsimp [factor]; ring
      _ ≤ (factor * factor) * (a + 1) ^ 2 := Nat.mul_le_mul_right _ factor_bound
      _ = _ := by ring
  exact (Nat.pow_le_pow_iff_left (by decide : (2 : ℕ) ≠ 0)).mp squared

/-- At error at most `15n/8192`, the number of maxima has an explicit exponential lower bound. -/
theorem disjoint_assignment_maxima_large_error (t : ℕ) (positive : 0 < t)
    (C : Circuit (Input (512 * t) 1) s) (maxOnly : MaxOnly C) (disjoint : RawAffineDisjoint C)
    (ε : ℝ) (error_nonneg : 0 ≤ ε) (error : ε ≤ 15 * ((512 * t : ℕ) : ℝ) / 8192)
    (approx : Approximates (512 * t) 1 (fun w => eval C w C.output) ε) :
    2 ^ (8 * t) ≤ 2 * (512 * t + 1) * ((512 * t) ^ 2 + 1) * (C.nonlinearGates.card + 1) := by
  have radius : 4 * ε + (t : ℝ) / 4 < ((4 * t : ℕ) : ℝ) + 1 := by
    push_cast at error ⊢
    linarith only [error]
  have bound := compressed_disjoint_assignment_gate_bound t (4 * t) positive le_rfl
    C maxOnly disjoint ε error_nonneg radius approx
  rw [show 104 * t - 22 * (4 * t) = 2 * (8 * t) by omega] at bound
  exact assignment_maxima_of_square _ _ _ bound

/-- At error at most `n/4096`, the exponential term for the number of maxima is `2^(41t)`. -/
theorem disjoint_assignment_maxima_small_error (t : ℕ) (positive : 0 < t)
    (C : Circuit (Input (512 * t) 1) s) (maxOnly : MaxOnly C) (disjoint : RawAffineDisjoint C)
    (ε : ℝ) (error_nonneg : 0 ≤ ε) (error : ε ≤ ((512 * t : ℕ) : ℝ) / 4096)
    (approx : Approximates (512 * t) 1 (fun w => eval C w C.output) ε) :
    2 ^ (41 * t) ≤ 2 * (512 * t + 1) * ((512 * t) ^ 2 + 1) * (C.nonlinearGates.card + 1) := by
  have radius : 4 * ε + (t : ℝ) / 4 < (t : ℝ) + 1 := by
    push_cast at error
    linarith only [error, Nat.cast_nonneg (α := ℝ) t]
  have bound := compressed_disjoint_assignment_gate_bound t t positive (by omega)
    C maxOnly disjoint ε error_nonneg radius approx
  rw [show 104 * t - 22 * t = 2 * (41 * t) by omega] at bound
  exact assignment_maxima_of_square _ _ _ bound

end PEqualNP.ResolutionCover.Assignment
