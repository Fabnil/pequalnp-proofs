import CompressionModel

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
