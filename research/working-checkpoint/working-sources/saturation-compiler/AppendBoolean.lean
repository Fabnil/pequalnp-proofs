import RelativeDeficitAssignment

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
