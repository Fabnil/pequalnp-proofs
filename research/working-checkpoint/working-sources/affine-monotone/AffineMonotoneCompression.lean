import AffineMonotoneCuts

namespace PEqualNP.ResolutionCover.AffineMonotone

open scoped BigOperators

variable {V : Type} {s t j : ℕ}

-- Only the tags are used: the maximum count is the existing prefix-counting lemma.
private noncomputable def tagGate : Gate V j → ScaledMaxPlus.Gate V j
  | .input i => .input i
  | .affine _ _ _ => .constant 0
  | .nonlinear _ _ l r => .maximum l r

private noncomputable def tagged (C : Circuit V s) : ScaledMaxPlus.Circuit V s where
  gates g := tagGate (C.gates g)
  output := C.output

private theorem tagged_maxima (C : Circuit V s) : (tagged C).maximumGates = C.nonlinearGates := by
  ext g
  simp only [ScaledMaxPlus.Circuit.mem_maximumGates, Circuit.mem_nonlinearGates]
  cases shape : C.gates g <;>
    simp [tagged, tagGate, ScaledMaxPlus.Circuit.isMaximum, Circuit.isNonlinear, shape]

private def prefixCount (C : Circuit V s) (j : ℕ) : ℕ :=
  (C.nonlinearGates.filter (fun g => g.val < j)).card

private theorem prefix_eq (C : Circuit V s) (j : ℕ) :
    ScaledMaxPlus.prefixMaxCount (tagged C) j = prefixCount C j := by
  simp only [ScaledMaxPlus.prefixMaxCount, prefixCount, tagged_maxima]

private theorem prefix_zero (C : Circuit V s) : prefixCount C 0 = 0 := by
  rw [← prefix_eq, ScaledMaxPlus.prefixMaxCount_zero]

private theorem prefix_full (C : Circuit V s) : prefixCount C s = C.nonlinearGates.card := by
  rw [← prefix_eq, ScaledMaxPlus.prefixMaxCount_full, tagged_maxima]

private theorem prefix_step (C : Circuit V s) (g : Fin s) :
    prefixCount C (g.val + 1) = prefixCount C g.val + (if g ∈ C.nonlinearGates then 1 else 0) := by
  simpa only [prefix_eq, tagged_maxima] using ScaledMaxPlus.prefixMaxCount_step (tagged C) g

private def RealizesBefore (C : Circuit V s) (j : ℕ) (D : MonotoneReal.Circuit V t)
    (read : CutInputs C → Fin t) : Prop :=
  ∀ w : V → ℝ,
    (∀ i, D.eval w (read (.inl i)) = w i) ∧
    ∀ m : ↥C.nonlinearGates, m.val.val < j → D.eval w (read (.inr m)) = eval C w m.val

private theorem read_affine [Fintype V] (C : Circuit V s) (j : ℕ)
    (D : MonotoneReal.Circuit V t) (read : CutInputs C → Fin t)
    (known : RealizesBefore C j D read) (w : V → ℝ) (g : Fin s) (earlier : g.val < j) :
    cutBias C g + ∑ u, cutCoeff C g u * D.eval w (read u) = eval C w g :=
  cutAffine_eq_of_known C g w (fun u => D.eval w (read u)) (known w).1
    (fun m hm => (known w).2 m (hm.trans_lt earlier))

private theorem advance_at_nonlinear [Fintype V] (C : Circuit V s) (g : Fin s)
    (f : ℝ × ℝ → ℝ) (mono : Monotone f) (l r : Fin g.val)
    (gate : C.gates g = .nonlinear f mono l r)
    (D : MonotoneReal.Circuit V t) (read : CutInputs C → Fin t)
    (known : RealizesBefore C g.val D read) :
    ∃ (t' : ℕ) (E : MonotoneReal.Circuit V t') (read' : CutInputs C → Fin t'),
      t' ≤ t + (2 * (Fintype.card (CutInputs C) + 1) + 1) ∧ RealizesBefore C (g.val + 1) E read' := by
  classical
  let gl := child g l
  let gr := child g r
  obtain ⟨tl, DL, liftL, sizeL, keepL, valueL⟩ := MonotoneReal.appendAffine D read
    (cutBias C gl) (cutCoeff C gl) (cutCoeff_nonneg C gl)
  obtain ⟨tr, DR, liftR, sizeR, keepR, valueR⟩ := MonotoneReal.appendAffine DL (liftL ∘ read)
    (cutBias C gr) (cutCoeff C gr) (cutCoeff_nonneg C gr)
  let op : MonotoneReal.Gate V tr := .binary f mono (liftR DL.output) DR.output
  let E := DR.appendGate op
  let reused : CutInputs C → Fin (tr + 1) := Fin.castSucc ∘ liftR ∘ liftL ∘ read
  let read' : CutInputs C → Fin (tr + 1)
    | .inl i => reused (.inl i)
    | .inr m => if m.val = g then E.output else reused (.inr m)
  have left (w : V → ℝ) : DL.eval w DL.output = eval C w gl := by
    rw [valueL]
    exact read_affine C g.val D read known w gl (child_lt g l)
  have right (w : V → ℝ) : DR.eval w DR.output = eval C w gr := by
    rw [valueR]
    simp_rw [Function.comp_apply, keepL]
    exact read_affine C g.val D read known w gr (child_lt g r)
  have current (w : V → ℝ) : E.eval w E.output = eval C w g := by
    change (DR.appendGate op).eval w (DR.appendGate op).output = _
    rw [MonotoneReal.eval_appendGate]
    change f (DR.eval w (liftR DL.output), DR.eval w DR.output) = _
    rw [keepR, left, right]
    conv_rhs => rw [eval, gate]
  have previous (w : V → ℝ) (u : CutInputs C) : E.eval w (reused u) = D.eval w (read u) := by
    simp only [E, reused, Function.comp_apply, MonotoneReal.eval_appendGate_previous, keepR, keepL]
  refine ⟨tr + 1, E, read', by omega, ?_⟩
  intro w
  refine ⟨fun i => (previous w (.inl i)).trans ((known w).1 i), ?_⟩
  intro m done
  by_cases atGate : m.val = g
  · simpa [read', atGate] using current w
  · have earlier : m.val.val < g.val := by
      have unequal : m.val.val ≠ g.val := fun h => atGate (Fin.ext h)
      omega
    simp only [read', ite_eq_right atGate]
    exact (previous w (.inr m)).trans ((known w).2 m earlier)

/-- The compiled size depends on the inputs and nonlinear gates. The length,
fanin and real biases of the affine parts do not enter the bound. -/
theorem compress_to_monotone_real [Fintype V] (C : Circuit V s) :
    ∃ (t' : ℕ) (D : MonotoneReal.Circuit V t'),
      t' ≤ ScaledMaxPlus.compressionBudget (Fintype.card V) C.nonlinearGates.card ∧
      ∀ w, D.eval w D.output = eval C w C.output := by
  classical
  let q := Fintype.card (CutInputs C)
  let base := Fintype.card V + 1
  let cost := 2 * (q + 1) + 1
  have prefixes (j : ℕ) : j ≤ s → ∃ (t : ℕ) (D : MonotoneReal.Circuit V t)
      (read : CutInputs C → Fin t),
      t ≤ base + cost * prefixCount C j ∧ RealizesBefore C j D read := by
    induction j with
    | zero =>
      intro _
      let D := MonotoneReal.inputAndZero (V := V)
      let read : CutInputs C → Fin base :=
        Sum.elim (MonotoneReal.inputNode (V := V)) (fun _ => D.output)
      refine ⟨base, D, read, by simp [prefix_zero], ?_⟩
      intro w
      refine ⟨fun i => MonotoneReal.eval_inputAndZero w i, fun m hm => ?_⟩
      exact False.elim (Nat.not_lt_zero _ hm)
    | succ j ih =>
      intro within
      let g : Fin s := ⟨j, by omega⟩
      obtain ⟨t, D, read, budget, known⟩ := ih (by omega)
      have counts := prefix_step C g
      by_cases counted : g ∈ C.nonlinearGates
      · have nonlinear : ∃ (f : ℝ × ℝ → ℝ) (mono : Monotone f) (l r : Fin g.val),
            C.gates g = .nonlinear f mono l r := by
          have truth := (C.mem_nonlinearGates g).mp counted
          cases gate : C.gates g <;> simp [Circuit.isNonlinear, gate] at truth
          exact ⟨_, _, _, _, rfl⟩
        obtain ⟨f, mono, l, r, gate⟩ := nonlinear
        obtain ⟨t', E, read', size, realized⟩ := advance_at_nonlinear C g f mono l r gate D read known
        have count : prefixCount C (j + 1) = prefixCount C j + 1 := by
          simpa only [ite_eq_left counted, g] using counts
        refine ⟨t', E, read', ?_, realized⟩
        rw [count, Nat.mul_add, Nat.mul_one]
        change t' ≤ t + cost at size
        omega
      · have count : prefixCount C (j + 1) = prefixCount C j := by
          simpa only [ite_eq_right counted, Nat.add_zero, g] using counts
        refine ⟨t, D, read, count.symm ▸ budget, ?_⟩
        intro w
        refine ⟨(known w).1, fun m hm => ?_⟩
        have unequal : m.val.val ≠ j := by
          intro eq
          have same : m.val = g := Fin.ext eq
          exact counted (same ▸ m.property)
        exact (known w).2 m (by omega)
  obtain ⟨t, D, read, size, known⟩ := prefixes s le_rfl
  obtain ⟨t', E, _, appendSize, _, value⟩ := MonotoneReal.appendAffine D read
    (cutBias C C.output) (cutCoeff C C.output) (cutCoeff_nonneg C C.output)
  refine ⟨t', E, ?_, fun w => ?_⟩
  · have totalSize : t' ≤ base + cost * prefixCount C s + (q + 1) := by
      change t' ≤ t + q + 1 at appendSize
      omega
    rw [prefix_full C] at totalSize
    have count : base + cost * C.nonlinearGates.card + (q + 1) =
        ScaledMaxPlus.compressionBudget (Fintype.card V) C.nonlinearGates.card := by
      simp only [base, cost, q, Fintype.card_sum, Fintype.card_coe, ScaledMaxPlus.compressionBudget]
      ring
    exact count ▸ totalSize
  · rw [value]
    exact read_affine C s D read known w C.output C.output.isLt

end PEqualNP.ResolutionCover.AffineMonotone
