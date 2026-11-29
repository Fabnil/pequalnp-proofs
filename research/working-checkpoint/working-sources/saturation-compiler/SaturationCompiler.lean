import SaturationRules
import AppendBoolean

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
