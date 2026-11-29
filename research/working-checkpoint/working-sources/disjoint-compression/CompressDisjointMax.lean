import AppendDisjoint
import CutSupportCompression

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
