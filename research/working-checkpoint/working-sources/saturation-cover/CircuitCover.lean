import AssignmentSaturationCompiler

namespace PEqualNP.ResolutionCover.Saturation

open PEqualNP.CircuitLowerBounds (Circuit Gate GateOp)

variable {d : ℕ}

/-- Relabel raw wires and insert `k` pre-existing gate wires after the inputs. -/
def copyIndex (k : ℕ) (ρ : Fin d → Fin d) (i : ℕ) : ℕ :=
  if raw : i < d then (ρ ⟨i, raw⟩).val else i + k

private theorem copyIndex_lt (k : ℕ) (ρ : Fin d → Fin d) {i t : ℕ}
    (valid : i < d + t) : copyIndex k ρ i < d + k + t := by
  by_cases raw : i < d
  · have bound := (ρ ⟨i, raw⟩).isLt
    simp only [copyIndex, raw, ↓reduceDIte]
    omega
  · simp only [copyIndex, raw, ↓reduceDIte]
    omega

private def copyGate (k : ℕ) (ρ : Fin d → Fin d) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (copyIndex k ρ)⟩

/-- Copy `B` after `A` and use the copied output. Its raw address map is `ρ`. -/
def appendCopy (A B : Circuit) (ρ : Fin d → Fin d) : Circuit where
  gates := A.gates ++ B.gates.map (copyGate A.size ρ)
  output := copyIndex A.size ρ B.output

theorem appendCopy_size (A B : Circuit) (ρ : Fin d → Fin d) :
    (appendCopy A B ρ).size = A.size + B.size := by
  simp [appendCopy, Circuit.size]

theorem appendCopy_output_lt (A B : Circuit) (ρ : Fin d → Fin d)
    (valid : B.output < d + B.size) : (appendCopy A B ρ).output < d + (appendCopy A B ρ).size := by
  rw [appendCopy_size]
  simpa only [appendCopy, Nat.add_assoc] using copyIndex_lt A.size ρ valid

theorem appendCopy_shape (A B : Circuit) (ρ : Fin d → Fin d)
    (shapeA : EarlierMonotone d A) (shapeB : EarlierMonotone d B) :
    EarlierMonotone d (appendCopy A B ρ) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro g member
    rcases List.mem_append.mp member with old | copied
    · exact shapeA.basis.1 g old
    · obtain ⟨original, hit, rfl⟩ := List.mem_map.mp copied
      exact shapeB.basis.1 original hit
  · intro g member
    rcases List.mem_append.mp member with old | copied
    · exact shapeA.basis.2 g old
    · obtain ⟨original, hit, rfl⟩ := List.mem_map.mp copied
      simpa only [copyGate, List.length_map] using shapeB.basis.2 original hit
  · change ∀ j : Fin (A.gates ++ B.gates.map (copyGate A.size ρ)).length,
      ∀ p ∈ ((A.gates ++ B.gates.map (copyGate A.size ρ)).get j).inputs, p < d + j.val
    intro j p member
    by_cases old : j.val < A.gates.length
    · have entry : (A.gates ++ B.gates.map (copyGate A.size ρ)).get j = A.gates.get ⟨j.val, old⟩ := by
        simp only [List.get_eq_getElem]
        exact List.getElem_append_left old
      rw [entry] at member
      exact shapeA.earlier ⟨j.val, old⟩ p member
    · have length : j.val < A.gates.length + B.gates.length := by
        simpa only [List.length_append, List.length_map] using j.isLt
      let i : Fin B.gates.length := ⟨j.val - A.gates.length, by omega⟩
      have entry : (A.gates ++ B.gates.map (copyGate A.size ρ)).get j =
          copyGate A.size ρ (B.gates.get i) := by
        simp only [List.get_eq_getElem]
        rw [List.getElem_append_right (Nat.le_of_not_gt old), List.getElem_map]
      rw [entry] at member
      obtain ⟨q, hit, rfl⟩ := List.mem_map.mp member
      have bound := copyIndex_lt A.size ρ (shapeB.earlier i q hit)
      have offset : A.size + i.val = j.val := by
        change A.gates.length + (j.val - A.gates.length) = j.val
        omega
      simpa only [Nat.add_assoc, offset] using bound

private def wireFold (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun v g => v ++ [g.op.eval (g.inputs.map fun i => v.getD i false)]) w

private theorem fold_keeps (gs : List Gate) (w : List Bool) (i : ℕ) (valid : i < w.length) :
    (wireFold gs w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    let value := g.op.eval (g.inputs.map fun p => w.getD p false)
    have earlier : i < (w ++ [value]).length := by simp; omega
    change (wireFold gs (w ++ [value])).getD i false = w.getD i false
    rw [ih _ earlier, List.getD_append _ _ _ _ valid]

private def copyRel (k : ℕ) (ρ : Fin d → Fin d) (w v : List Bool) : Prop :=
  ∀ i, v.getD (copyIndex k ρ i) false = w.getD i false

-- The two wire lists acquire one equal new value at each copied gate.
-- This adapts the wire-relation argument of `FanoPrivateLeaves.Restriction.resize_gates`.
private theorem copyRel_append (k : ℕ) (ρ : Fin d → Fin d) (w v : List Bool) (t : ℕ)
    (left : w.length = d + t) (right : v.length = d + k + t)
    (rel : copyRel k ρ w v) (b : Bool) : copyRel k ρ (w ++ [b]) (v ++ [b]) := by
  intro i
  by_cases valid : i < w.length
  · have copied : copyIndex k ρ i < v.length := by
      rw [right]
      exact copyIndex_lt k ρ (left ▸ valid)
    simpa only [List.getD_append _ _ _ _ valid, List.getD_append _ _ _ _ copied] using rel i
  · have noRaw : ¬ i < d := by omega
    have copied : v.length ≤ copyIndex k ρ i := by simp only [copyIndex, noRaw, ↓reduceDIte]; omega
    have offset : copyIndex k ρ i - v.length = i - w.length := by
      simp only [copyIndex, noRaw, ↓reduceDIte]
      omega
    rw [List.getD_append_right _ _ _ _ copied, List.getD_append_right _ _ _ _ (Nat.le_of_not_gt valid), offset]

private theorem copy_fold_rel (k : ℕ) (ρ : Fin d → Fin d) (gs : List Gate)
    (w v : List Bool) (t : ℕ) (left : w.length = d + t) (right : v.length = d + k + t)
    (rel : copyRel k ρ w v) : copyRel k ρ (wireFold gs w) (wireFold (gs.map (copyGate k ρ)) v) := by
  induction gs generalizing t w v with
  | nil => exact rel
  | cons g gs ih =>
    let b := g.op.eval (g.inputs.map fun i => w.getD i false)
    have same : (copyGate k ρ g).op.eval
        ((copyGate k ρ g).inputs.map fun i => v.getD i false) = b := by
      simp only [copyGate, b, List.map_map]
      apply congrArg g.op.eval
      exact List.map_congr_left (fun p _ => rel p)
    change copyRel k ρ (wireFold gs (w ++ [b]))
      (wireFold (gs.map (copyGate k ρ)) (v ++ [_]))
    rw [same]
    exact ih _ _ (t+1) (by simp [left, Nat.add_assoc]) (by simp [right, Nat.add_assoc])
      (copyRel_append k ρ w v t left right rel b)

theorem appendCopy_keeps (A B : Circuit) (ρ : Fin d → Fin d) (x : Fin d → Bool)
    (i : ℕ) (valid : i < d + A.size) : (appendCopy A B ρ).wireOn x i = A.wireOn x i := by
  have bound : i < (A.wires (List.ofFn x)).length := by simpa [wires_length] using valid
  have keeps := fold_keeps (B.gates.map (copyGate A.size ρ)) (A.wires (List.ofFn x)) i bound
  simpa only [appendCopy, Circuit.wireOn, Circuit.wires, wireFold, List.foldl_append] using keeps

theorem appendCopy_wire (A B : Circuit) (ρ : Fin d → Fin d) (x : Fin d → Bool) (i : ℕ) :
    (appendCopy A B ρ).wireOn x (copyIndex A.size ρ i) = B.wireOn (fun j => x (ρ j)) i := by
  let w := List.ofFn (fun j => x (ρ j))
  let v := A.wires (List.ofFn x)
  have right : v.length = d + A.size := by simp [v, wires_length]
  have initial : copyRel A.size ρ w v := by
    intro p
    by_cases raw : p < d
    · let q := ρ ⟨p, raw⟩
      have agrees := fold_keeps A.gates (List.ofFn x) q.val (by simp)
      change v.getD q.val false = (List.ofFn x).getD q.val false at agrees
      simp only [copyIndex, raw, ↓reduceDIte]
      change v.getD q.val false = w.getD p false
      rw [agrees]
      simp [w, q, List.getD_eq_getElem?_getD, raw]
    · have large : ¬ p + A.size < v.length := by omega
      simp [copyIndex, raw, w, List.getD_eq_getElem?_getD, large]
  have rel := copy_fold_rel A.size ρ B.gates w v 0 (by simp [w]) (by simpa using right) initial
  simpa only [w, v, appendCopy, Circuit.wireOn, Circuit.wires, wireFold, List.foldl_append] using rel i

/-- Relabel a circuit on the same raw input set. -/
def relabelInputs (B : Circuit) (ρ : Fin d → Fin d) : Circuit := appendCopy ⟨[], 0⟩ B ρ

theorem relabelInputs_eval (B : Circuit) (ρ : Fin d → Fin d) (x : Fin d → Bool) :
    (relabelInputs B ρ).eval (List.ofFn x) = B.eval (List.ofFn (fun i => x (ρ i))) :=
  appendCopy_wire ⟨[], 0⟩ B ρ x B.output

private theorem empty_shape (d : ℕ) : EarlierMonotone d ⟨[], 0⟩ := by
  refine ⟨⟨?_, ?_⟩, fun j => Fin.elim0 j⟩
  · intro g member
    change g ∈ ([] : List Gate) at member
    simp at member
  · intro g member
    change g ∈ ([] : List Gate) at member
    simp at member

theorem appendOrCopy (A B : Circuit) (ρ : Fin d → Fin d)
    (shapeA : EarlierMonotone d A) (shapeB : EarlierMonotone d B)
    (outA : A.output < d + A.size) (outB : B.output < d + B.size) :
    ∃ E : Circuit, E.size = A.size + B.size + 1 ∧ EarlierMonotone d E ∧ E.output < d + E.size ∧
      ∀ x : Fin d → Bool, E.eval (List.ofFn x) = true ↔
        A.eval (List.ofFn x) = true ∨ B.eval (List.ofFn (fun i => x (ρ i))) = true := by
  let D := appendCopy A B ρ
  have outD : D.output < d + D.size := appendCopy_output_lt A B ρ outB
  have inside : ∀ i ∈ [A.output, D.output], i < d + D.size := by
    intro i member
    rcases List.mem_cons.mp member with same | last
    · subst i
      exact outA.trans_le (by rw [appendCopy_size]; omega)
    · rcases List.mem_singleton.mp last with rfl
      exact outD
  obtain ⟨E, size, shape, _, output, value⟩ := appendMonotoneGate D (appendCopy_shape A B ρ shapeA shapeB)
    .or [A.output, D.output] (Or.inr rfl) (by simp) inside
  refine ⟨E, by simpa only [D, appendCopy_size] using size, shape, output, ?_⟩
  intro x
  change E.wireOn x E.output = true ↔
    A.wireOn x A.output = true ∨ B.wireOn (fun i => x (ρ i)) B.output = true
  rw [value x]
  simp only [List.map_cons, List.map_nil, GateOp.eval, List.any_cons, List.any_nil, id_eq,
    Bool.or_false, Bool.or_eq_true_iff]
  have kept : D.wireOn x A.output = A.wireOn x A.output := appendCopy_keeps A B ρ x A.output outA
  have copied : D.wireOn x D.output = B.wireOn (fun i => x (ρ i)) B.output := appendCopy_wire A B ρ x B.output
  rw [kept, copied]

/-- A nonempty list of relabelled copies joined by a binary OR tree. -/
theorem disjoin_copies (B : Circuit) (shape : EarlierMonotone d B)
    (valid : B.output < d+B.size) (maps : List (Fin d → Fin d)) (nonempty : maps ≠ []) :
    ∃ E : Circuit, E.size = maps.length * B.size + (maps.length-1) ∧ EarlierMonotone d E ∧
      E.output < d + E.size ∧
      ∀ x : Fin d → Bool, E.eval (List.ofFn x) = true ↔
        ∃ ρ ∈ maps, B.eval (List.ofFn (fun i => x (ρ i))) = true := by
  induction maps with
  | nil => exact (nonempty rfl).elim
  | cons ρ maps ih =>
    by_cases rest : maps = []
    · subst maps
      refine ⟨relabelInputs B ρ, ?_, appendCopy_shape ⟨[],0⟩ B ρ (empty_shape d) shape,
        appendCopy_output_lt ⟨[],0⟩ B ρ valid, ?_⟩
      · rw [relabelInputs, appendCopy_size]
        simp [Circuit.size]
      · intro x
        rw [relabelInputs_eval]
        simp
    · obtain ⟨A, sizeA, shapeA, outA, valueA⟩ := ih rest
      obtain ⟨E, sizeE, shapeE, outE, valueE⟩ := appendOrCopy A B ρ shapeA shape outA valid
      refine ⟨E, ?_, shapeE, outE, ?_⟩
      · have positive : 0 < maps.length := List.length_pos_iff.mpr rest
        rw [sizeE, sizeA, List.length_cons, Nat.add_mul]
        simp only [one_mul]
        omega
      · intro x
        rw [valueE x, valueA x]
        simp only [List.mem_cons]
        constructor
        · rintro (⟨σ, member, hit⟩ | hit)
          · exact ⟨σ, Or.inr member, hit⟩
          · exact ⟨ρ, Or.inl rfl, hit⟩
        · rintro ⟨σ, rfl | member, hit⟩
          · exact Or.inr hit
          · exact Or.inl ⟨σ, member, hit⟩

end PEqualNP.ResolutionCover.Saturation
