import CutDiagrams

namespace PEqualNP.ResolutionCover.PathScale

open scoped BigOperators
open AffineMonotone (Circuit MaxOnly child child_lt cutCoeff cutCoeff_nonneg cutCoeff_zero_of_later
  cutAffine_eq_of_known deficitSlack deficit_cutBias_zero deficit_nonlinear_shape)

variable {V : Type} {s : ℕ}

private theorem exists_deficit_operands (C : Circuit V s) (g : ↥C.deficit.nonlinearGates) :
    ∃ p : Fin g.val.val × Fin g.val.val, ∃ (f : ℝ × ℝ → ℝ) (mono : Monotone f),
      C.deficit.gates g.val = .nonlinear f mono p.1 p.2 := by
  have counted := (C.deficit.mem_nonlinearGates g.val).mp g.property
  cases gate : C.deficit.gates g.val with
  | input i => simp [AffineMonotone.Circuit.isNonlinear, gate] at counted
  | affine bias weight nonneg => simp [AffineMonotone.Circuit.isNonlinear, gate] at counted
  | nonlinear f mono l r => exact ⟨(l, r), f, mono, rfl⟩

noncomputable def deficitOperands (C : Circuit V s) (g : ↥C.deficit.nonlinearGates) :
    Fin g.val.val × Fin g.val.val := Classical.choose (exists_deficit_operands C g)

theorem deficitOperands_shape (C : Circuit V s) (g : ↥C.deficit.nonlinearGates) :
    ∃ (f : ℝ × ℝ → ℝ) (mono : Monotone f),
      C.deficit.gates g.val = .nonlinear f mono (deficitOperands C g).1 (deficitOperands C g).2 :=
  Classical.choose_spec (exists_deficit_operands C g)

private theorem deficitOperands_nonneg (C : Circuit V s) (maxOnly : MaxOnly C)
    (g : ↥C.deficit.nonlinearGates) :
    0 ≤ deficitSlack C g.val (deficitOperands C g).1 ∧
      0 ≤ deficitSlack C g.val (deficitOperands C g).2 := by
  obtain ⟨f, mono, shape⟩ := deficitOperands_shape C g
  obtain ⟨_, left, right, _⟩ := deficit_nonlinear_shape C maxOnly g.val shape
  exact ⟨left, right⟩

noncomputable def deficitCut (C : Circuit V s) (u : Fin s) (offset : ℝ) (nonneg : 0 ≤ offset) :
    CutForm V ↥C.deficit.nonlinearGates where
  offset := offset
  raw v := cutCoeff C.deficit u (.inl v)
  prior g := cutCoeff C.deficit u (.inr g)
  offset_nonneg := nonneg
  raw_nonneg v := cutCoeff_nonneg C.deficit u (.inl v)
  prior_nonneg g := cutCoeff_nonneg C.deficit u (.inr g)

/-- Cut the deficit circuit at each minimum, incorporating its two shifts into
the corresponding operand cuts. -/
noncomputable def deficitDiagram (C : Circuit V s) (maxOnly : MaxOnly C) :
    Diagram V C.deficit.nonlinearGates where
  left g := deficitCut C (child g.val (deficitOperands C g).1)
    (deficitSlack C g.val (deficitOperands C g).1) (deficitOperands_nonneg C maxOnly g).1
  right g := deficitCut C (child g.val (deficitOperands C g).2)
    (deficitSlack C g.val (deficitOperands C g).2) (deficitOperands_nonneg C maxOnly g).2
  output := deficitCut C C.deficit.output 0 le_rfl

theorem deficitDiagram_prior_zero_of_not_lt (C : Circuit V s) (maxOnly : MaxOnly C)
    (g h : ↥C.deficit.nonlinearGates) (later : ¬ h.val.val < g.val.val) :
    ((deficitDiagram C maxOnly).left g).prior h = 0 ∧
      ((deficitDiagram C maxOnly).right g).prior h = 0 :=
  ⟨cutCoeff_zero_of_later C.deficit _ h ((child_lt g.val _).trans_le (Nat.le_of_not_lt later)),
    cutCoeff_zero_of_later C.deficit _ h ((child_lt g.val _).trans_le (Nat.le_of_not_lt later))⟩

theorem deficitCut_eval_of_known [Fintype V] (C : Circuit V s) (u : Fin s)
    (offset : ℝ) (nonneg : 0 ≤ offset) (x : V → Bool) (y : ↥C.deficit.nonlinearGates → ℝ)
    (known : ∀ h : ↥C.deficit.nonlinearGates, h.val.val ≤ u.val →
      y h = AffineMonotone.eval C.deficit (MonotoneReal.binary x) h.val) :
    (deficitCut C u offset nonneg).eval x y =
      AffineMonotone.eval C.deficit (MonotoneReal.binary x) u + offset := by
  let env : AffineMonotone.CutInputs C.deficit → ℝ := Sum.elim (MonotoneReal.binary x) y
  have cut := cutAffine_eq_of_known C.deficit u (MonotoneReal.binary x) env (fun _ => rfl) known
  rw [deficit_cutBias_zero C u, zero_add, Fintype.sum_sum_type] at cut
  unfold CutForm.eval
  rw [add_assoc, add_comm ((deficitCut C u offset nonneg).offset)]
  exact congrArg (fun z : ℝ => z + offset) cut

theorem gateValue_deficitDiagram [Fintype V] (C : Circuit V s) (maxOnly : MaxOnly C)
    (x : V → Bool) (g : ↥C.deficit.nonlinearGates) :
    (deficitDiagram C maxOnly).gateValue x g =
      AffineMonotone.eval C.deficit (MonotoneReal.binary x) g.val := by
  let D := deficitDiagram C maxOnly
  have known (p : Fin g.val.val) (h : ↥C.deficit.nonlinearGates)
      (before : h.val.val ≤ (child g.val p).val) :
      D.earlierValues x g h = AffineMonotone.eval C.deficit (MonotoneReal.binary x) h.val := by
    have earlier := before.trans_lt (child_lt g.val p)
    rw [Diagram.earlierValues, ite_eq_left earlier]
    exact gateValue_deficitDiagram C maxOnly x h
  obtain ⟨f, mono, shape⟩ := deficitOperands_shape C g
  have formula := (deficit_nonlinear_shape C maxOnly g.val shape).1
  rw [Diagram.gateValue_eq, AffineMonotone.eval, shape]
  change _ = f (_, _)
  rw [formula]
  exact congrArg₂ min
    (deficitCut_eval_of_known C _ _ _ x _ (known (deficitOperands C g).1))
    (deficitCut_eval_of_known C _ _ _ x _ (known (deficitOperands C g).2))
termination_by g.val.val
decreasing_by exact earlier

theorem eval_deficitDiagram [Fintype V] (C : Circuit V s) (maxOnly : MaxOnly C) (x : V → Bool) :
    (deficitDiagram C maxOnly).eval x =
      AffineMonotone.eval C.deficit (MonotoneReal.binary x) C.deficit.output := by
  change (deficitCut C C.deficit.output 0 le_rfl).eval x ((deficitDiagram C maxOnly).gateValue x) = _
  simpa only [add_zero] using deficitCut_eval_of_known C C.deficit.output 0 le_rfl
    x ((deficitDiagram C maxOnly).gateValue x) (fun h _ => gateValue_deficitDiagram C maxOnly x h)

end PEqualNP.ResolutionCover.PathScale
