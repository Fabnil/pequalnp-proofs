import AssignmentSaturationCompiler
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Log

/-!
# Partial saturation of binary assignment approximations

A Boolean test for the all-one value is amplified by a disjunction of
column relabellings. A finite counting argument covers every permutation
mask using a small family of shifts of any sufficiently dense subset.
Column permutations preserve capped matching size. Monotonicity of the
real evaluator lifts success from a permutation mask to any supergraph.

The resulting exact gate bound gives a tradeoff between the density of
permutation masks attaining the all-one value and the number of binary
maxima in an approximate real assignment circuit. The marked weight
projection transfers it to fixed degree-three perfect 3DM boards. The
Boolean lower bound for the promised matching separator is a hypothesis.
-/

namespace PEqualNP.ResolutionCover.Saturation

variable {G I : Type*}

private noncomputable def badTuples [Fintype G] (e : Equiv.Perm G) (A : Finset G) (k : ℕ) :
    Finset (Fin k → G) := by
  classical
  exact Finset.univ.filter fun x => ∀ i, e (x i) ∉ A

private theorem mem_badTuples [Fintype G] (e : Equiv.Perm G) (A : Finset G) (k : ℕ)
    (x : Fin k → G) : x ∈ badTuples e A k ↔ ∀ i, e (x i) ∉ A := by
  classical
  simp [badTuples]

private noncomputable def badTuplesEquiv [Fintype G] [DecidableEq G]
    (e : Equiv.Perm G) (A : Finset G) (k : ℕ) :
    ↥(badTuples e A k) ≃ (Fin k → ↥(Aᶜ)) where
  toFun x i := ⟨e (x.val i), Finset.mem_compl.mpr ((mem_badTuples e A k x.val).mp x.property i)⟩
  invFun y := ⟨fun i => e.symm (y i).val, (mem_badTuples e A k _).mpr fun i => by
    simpa only [e.apply_symm_apply] using Finset.mem_compl.mp (y i).property⟩
  left_inv x := Subtype.ext (funext fun i => e.symm_apply_apply (x.val i))
  right_inv y := funext fun i => Subtype.ext (e.apply_symm_apply (y i).val)

private theorem badTuples_card [Fintype G] [DecidableEq G] (e : Equiv.Perm G) (A : Finset G)
    (k : ℕ) : (badTuples e A k).card = (Fintype.card G - A.card)^k := by
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, Finset.card_compl] using
    Fintype.card_congr (badTuplesEquiv e A k)

/-- Each label forbids precisely the tuples whose images lie in the complement.
When the union of these families cannot exhaust all tuples, one tuple works for every label. -/
theorem exists_equiv_cover [Fintype I] [Fintype G] (e : I → Equiv.Perm G) (A : Finset G) (k : ℕ)
    (enough : Fintype.card I * (Fintype.card G - A.card)^k < (Fintype.card G)^k) :
    ∃ shifts : Fin k → G, ∀ p : I, ∃ i, e p (shifts i) ∈ A := by
  classical
  let bad : Finset (Fin k → G) := Finset.univ.biUnion fun p : I => badTuples (e p) A k
  have size : bad.card ≤ Fintype.card I * (Fintype.card G - A.card)^k := by
    simpa only [bad, Finset.card_univ] using Finset.card_biUnion_le_card_mul (Finset.univ : Finset I)
      (fun p => badTuples (e p) A k) ((Fintype.card G - A.card)^k)
      (fun p _ => (badTuples_card (e p) A k).le)
  have proper : bad.card < (Finset.univ : Finset (Fin k → G)).card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    exact size.trans_lt enough
  obtain ⟨x, hx⟩ := Finset.sdiff_nonempty_of_card_lt_card proper
  have avoided := (Finset.mem_sdiff.mp hx).2
  refine ⟨x, fun p => ?_⟩
  by_contra missing
  exact avoided (Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _,
    (mem_badTuples (e p) A k x).mpr (fun i hit => missing ⟨i, hit⟩)⟩)

theorem exists_mul_cover [Group G] [Fintype G] (A : Finset G) (k : ℕ)
    (enough : Fintype.card G * (Fintype.card G - A.card)^k < (Fintype.card G)^k) :
    ∃ shifts : Fin k → G, ∀ p : G, ∃ i, p * shifts i ∈ A :=
  exists_equiv_cover Equiv.mulLeft A k enough

private def transFrom (p : Equiv.Perm I) : Equiv.Perm (Equiv.Perm I) where
  toFun q := p.trans q
  invFun q := p.symm.trans q
  left_inv q := Equiv.ext fun i => by simp only [Equiv.trans_apply, p.apply_symm_apply]
  right_inv q := Equiv.ext fun i => by simp only [Equiv.trans_apply, p.symm_apply_apply]

theorem exists_perm_trans_cover [Fintype I] [DecidableEq I] (A : Finset (Equiv.Perm I)) (k : ℕ)
    (enough : Fintype.card (Equiv.Perm I) * (Fintype.card (Equiv.Perm I) - A.card)^k <
      (Fintype.card (Equiv.Perm I))^k) :
    ∃ shifts : Fin k → Equiv.Perm I, ∀ p : Equiv.Perm I, ∃ i, p.trans (shifts i) ∈ A :=
  exists_equiv_cover transFrom A k enough

end PEqualNP.ResolutionCover.Saturation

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

namespace PEqualNP.ResolutionCover.Saturation

open PEqualNP.CircuitLowerBounds (Circuit)
open Assignment (Input Approximates BipartitePerfect AtMostMatched matrixWires)
open AffineMonotone (MaxOnly eval baseline)
open MonotoneReal (inputWeights bitValue)

variable {n s : ℕ}

/-- The Boolean matrix consisting of the edges of a single permutation. -/
def permMatrix (p : Equiv.Perm (Fin n)) (ij : Fin n × Fin n) : Bool :=
  decide (ij.2 = p ij.1)

def relabelColumns (σ : Equiv.Perm (Fin n)) (x : Fin n × Fin n → Bool)
    (ij : Fin n × Fin n) : Bool := x (ij.1, σ.symm ij.2)

theorem relabel_permMatrix (σ p : Equiv.Perm (Fin n)) :
    relabelColumns σ (permMatrix p) = permMatrix (p.trans σ) := by
  funext ij
  exact decide_eq_decide.mpr σ.symm_apply_eq

theorem relabel_atMostMatched (σ : Equiv.Perm (Fin n)) {q : ℕ}
    {x : Fin n × Fin n → Bool} (limited : AtMostMatched q x) :
    AtMostMatched q (relabelColumns σ x) := by
  intro p
  exact limited (p.trans σ.symm)

private noncomputable def columnInputMap (σ : Equiv.Perm (Fin n))
    (j : Fin (Fintype.card (Input n 1))) : Fin (Fintype.card (Input n 1)) :=
  let e := Fintype.equivFin (Input n 1)
  let v := e.symm j
  e (v.1, (v.2.1, σ.symm v.2.2))

private theorem relabel_matrixInput (σ : Equiv.Perm (Fin n)) (x : Fin n × Fin n → Bool) :
    List.ofFn (fun j => x ((Fintype.equivFin (Input n 1)).symm (columnInputMap σ j)).2) =
      matrixInput n (relabelColumns σ x) := by
  unfold matrixInput
  congr 1
  funext j
  simp [columnInputMap, relabelColumns]

/-- Permutation masks at which the real circuit already attains its all-one value. -/
noncomputable def permSaturators (n : ℕ) (F : (Input n 1 → ℝ) → ℝ) :
    Finset (Equiv.Perm (Fin n)) := by
  classical
  exact Finset.univ.filter fun p => F (inputWeights (matrixWires n 1) (permMatrix p)) = F (fun _ => 1)

@[simp] theorem mem_permSaturators {F : (Input n 1 → ℝ) → ℝ} {p : Equiv.Perm (Fin n)} :
    p ∈ permSaturators n F ↔
      F (inputWeights (matrixWires n 1) (permMatrix p)) = F (fun _ => 1) := by
  classical
  simp [permSaturators]

private theorem eval_reaches_baseline_of_subgraph (C : AffineMonotone.Circuit (Input n 1) s)
    {x y : Fin n × Fin n → Bool} (inside : ∀ ij, x ij = true → y ij = true)
    (hit : eval C (inputWeights (matrixWires n 1) x) C.output = baseline C C.output) :
    eval C (inputWeights (matrixWires n 1) y) C.output = baseline C C.output := by
  apply le_antisymm (Assignment.eval_point_le_baseline C (fun v => y v.2) C.output)
  rw [← hit]
  apply Assignment.eval_monotone C C.output
  intro v
  change bitValue (x v.2) ≤ bitValue (y v.2)
  cases bit : x v.2 with
  | false => cases y v.2 <;> simp [bitValue]
  | true => simp [inside v.2 bit]

private theorem compile_matrix_baseline (C : AffineMonotone.Circuit (Input n 1) s)
    (maxOnly : MaxOnly C) :
    ∃ B : Circuit, EarlierMonotone (Fintype.card (Input n 1)) B ∧
      B.output < Fintype.card (Input n 1) + B.size ∧
      B.size ≤ ScaledMaxPlus.compressionBudget (n*n) C.nonlinearGates.card ∧
      ∀ x, B.eval (matrixInput n x) = true ↔
        eval C (inputWeights (matrixWires n 1) x) C.output = baseline C C.output := by
  obtain ⟨B, shape, ready, size, detects⟩ := compile_baseline_eq C maxOnly
  refine ⟨B, shape, ready, ?_, ?_⟩
  · simpa only [Input, Fintype.card_prod, Fintype.card_fin, one_mul] using size
  · intro x
    let flat := fun i => x ((Fintype.equivFin (Input n 1)).symm i).2
    have decoded : (fun v => flat (Fintype.equivFin (Input n 1) v)) = fun v => x v.2 := by
      funext v
      simp [flat]
    have answer := detects flat
    rw [decoded] at answer
    exact answer

/-- A family of column relabellings that covers the permutation masks by
saturating inputs gives an ordinary monotone matching separator. -/
theorem covered_assignment_compiler (q k : ℕ) (C : AffineMonotone.Circuit (Input n 1) s)
    (maxOnly : MaxOnly C) (shifts : Fin k → Equiv.Perm (Fin n))
    (cover : ∀ p : Equiv.Perm (Fin n), ∃ j : Fin k,
      p.trans (shifts j) ∈ permSaturators n (fun w => eval C w C.output))
    (negatives : ∀ x, AtMostMatched q x →
      eval C (inputWeights (matrixWires n 1) x) C.output < baseline C C.output) :
    ∃ E : Circuit, EarlierMonotone (Fintype.card (Input n 1)) E ∧
      E.output < Fintype.card (Input n 1) + E.size ∧
      E.size ≤ k * ScaledMaxPlus.compressionBudget (n*n) C.nonlinearGates.card + (k-1) ∧
      AssignmentSeparator n q E := by
  classical
  obtain ⟨B, shape, ready, size, detects⟩ := compile_matrix_baseline C maxOnly
  let maps := List.ofFn (fun i => columnInputMap (shifts i))
  have length : maps.length = k := List.length_ofFn
  have nonempty : maps ≠ [] := by
    obtain ⟨i, _⟩ := cover (Equiv.refl (Fin n))
    intro empty
    rw [empty] at length
    exact Nat.not_lt_zero i.val (length.symm ▸ i.isLt)
  obtain ⟨E, exactSize, shapeE, readyE, detectsE⟩ := disjoin_copies B shape ready maps nonempty
  have tests (x : Fin n × Fin n → Bool) : E.eval (matrixInput n x) = true ↔
      ∃ i, B.eval (matrixInput n (relabelColumns (shifts i) x)) = true := by
    rw [matrixInput, detectsE]
    constructor
    · rintro ⟨ρ, member, pass⟩
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp member
      exact ⟨i, relabel_matrixInput (shifts i) x ▸ pass⟩
    · rintro ⟨i, pass⟩
      refine ⟨columnInputMap (shifts i), List.mem_ofFn.mpr ⟨i, rfl⟩, ?_⟩
      rwa [relabel_matrixInput]
  refine ⟨E, shapeE, readyE, ?_, ?_⟩
  · rw [exactSize, length]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left k size) _
  · intro x
    constructor
    · rintro ⟨p, edges⟩
      obtain ⟨i, covers⟩ := cover p
      apply (tests x).mpr
      refine ⟨i, (detects _).mpr ?_⟩
      apply eval_reaches_baseline_of_subgraph C (x := relabelColumns (shifts i) (permMatrix p))
      · intro ij bit
        have edge : (shifts i).symm ij.2 = p ij.1 := of_decide_eq_true bit
        change x (ij.1, (shifts i).symm ij.2) = true
        rw [edge]
        exact edges ij.1
      · rw [relabel_permMatrix]
        exact mem_permSaturators.mp covers
    · intro limited
      cases answer : E.eval (matrixInput n x) with
      | false => rfl
      | true =>
        obtain ⟨i, hit⟩ := (tests x).mp answer
        exact (ne_of_lt (negatives _ (relabel_atMostMatched _ limited)) ((detects _).mp hit)).elim

/-- The finite covering criterion is applied to column permutations of the
same compiled circuit. Only a strict gap below the baseline is used on negatives. -/
theorem partial_saturation_assignment_lower_bound (q L k : ℕ)
    (C : AffineMonotone.Circuit (Input n 1) s) (maxOnly : MaxOnly C)
    (enough : n.factorial *
      (n.factorial - (permSaturators n (fun w => eval C w C.output)).card)^k < n.factorial^k)
    (negatives : ∀ x, AtMostMatched q x →
      eval C (inputWeights (matrixWires n 1) x) C.output < baseline C C.output)
    (lower : AssignmentLower n q L) :
    L ≤ k * ScaledMaxPlus.compressionBudget (n*n) C.nonlinearGates.card + (k-1) := by
  obtain ⟨shifts, cover⟩ := exists_perm_trans_cover
    (permSaturators n (fun w => eval C w C.output)) k
    (by simpa only [Fintype.card_perm, Fintype.card_fin] using enough)
  obtain ⟨E, shape, ready, size, separates⟩ :=
    covered_assignment_compiler q k C maxOnly shifts cover negatives
  exact (lower E shape ready separates).trans size

theorem partial_saturation_approx_assignment_lower_bound (q L k : ℕ)
    (C : AffineMonotone.Circuit (Input n 1) s) (maxOnly : MaxOnly C) (ε : ℝ)
    (gap : 2*ε < (n : ℝ)-(q : ℝ)) (approx : Approximates n 1 (fun w => eval C w C.output) ε)
    (enough : n.factorial *
      (n.factorial - (permSaturators n (fun w => eval C w C.output)).card)^k < n.factorial^k)
    (lower : AssignmentLower n q L) :
    L ≤ k * ScaledMaxPlus.compressionBudget (n*n) C.nonlinearGates.card + (k-1) := by
  apply partial_saturation_assignment_lower_bound q L k C maxOnly enough _ lower
  intro x limited
  let F := fun w => eval C w C.output
  have top := (Assignment.matrix_assignment_caps n 1 q F ε approx (fun _ => true)).1
    ⟨Equiv.refl _, fun _ => rfl⟩
  have below := (Assignment.matrix_assignment_caps n 1 q F ε approx x).2 limited
  simp only [Nat.cast_one, one_mul, Assignment.matrix_inputWeights_true] at top below
  change F (inputWeights (matrixWires n 1) x) < F (fun _ => 1)
  linarith only [below, top, gap]

end PEqualNP.ResolutionCover.Saturation

namespace PEqualNP.ResolutionCover.Saturation

open Assignment (Input Approximates)
open AffineMonotone (MaxOnly eval)

/-- If at least a `1/b` fraction of the masks hit the baseline, each block
of `b` independent shifts cuts the union-bound failure estimate by at least half. -/
theorem density_cover_budget {N A b : ℕ} (positive : 0 < N) (size : A ≤ N)
    (density : N ≤ b*A) :
    N * (N-A)^(b*(Nat.log 2 N+1)) < N^(b*(Nat.log 2 N+1)) := by
  let D := N-A
  have split : D + A = N := Nat.sub_add_cancel size
  have d_le : D ≤ N := Nat.sub_le _ _
  have half : 2*D^b ≤ N^b := by
    cases b with
    | zero => simp at density; omega
    | succ b =>
      have mul : D^b*D ≤ b.succ*D^b*A := by
        calc
          D^b*D ≤ D^b*(b.succ*A) := Nat.mul_le_mul_left _ (d_le.trans density)
          _ = b.succ*D^b*A := by ac_rfl
      calc
        2*D^b.succ = D^b.succ + D^b.succ := by rw [two_mul]
        _ ≤ D^b.succ + b.succ*D^b*A := Nat.add_le_add_left (by simpa only [pow_succ] using mul) _
        _ ≤ N^b.succ := by
          simpa only [Nat.cast_id, Nat.succ_sub_one, split] using
            pow_add_mul_le_add_pow (a := D) (b := A) (Nat.zero_le _) (Nat.zero_le _) b.succ
  let H := Nat.log 2 N+1
  have width : N < 2^H := Nat.lt_pow_succ_log_self (by decide) N
  have wider : 2^H * (D^b)^H ≤ (N^b)^H := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left half H
  change N * D^(b*H) < N^(b*H)
  rw [pow_mul, pow_mul]
  by_cases zero : (D^b)^H = 0
  · rw [zero, Nat.mul_zero]
    exact pow_pos (pow_pos positive _) _
  · exact (Nat.mul_lt_mul_of_pos_right width (Nat.pos_of_ne_zero zero)).trans_le wider

private theorem permSaturators_card_le (n : ℕ) (F : (Input n 1 → ℝ) → ℝ) :
    (permSaturators n F).card ≤ n.factorial := by
  simpa only [Fintype.card_perm, Fintype.card_fin] using Finset.card_le_univ (permSaturators n F)

/-- An inverse-polynomial fraction of saturating masks adds a polynomial
factor to the size of the Boolean separator. -/
theorem dense_saturation_approx_assignment_lower_bound {n s : ℕ} (q L b : ℕ)
    (C : AffineMonotone.Circuit (Input n 1) s) (maxOnly : MaxOnly C) (ε : ℝ)
    (gap : 2*ε < (n : ℝ)-(q : ℝ)) (approx : Approximates n 1 (fun w => eval C w C.output) ε)
    (density : n.factorial ≤ b*(permSaturators n (fun w => eval C w C.output)).card)
    (lower : AssignmentLower n q L) :
    let k := b*(Nat.log 2 n.factorial+1)
    L ≤ k * ScaledMaxPlus.compressionBudget (n*n) C.nonlinearGates.card + (k-1) :=
  partial_saturation_approx_assignment_lower_bound q L _ C maxOnly ε gap approx
    (density_cover_budget (Nat.factorial_pos n) (permSaturators_card_le _ _) density) lower

/-- A quantitative bound on the number of saturating permutation masks.
It also applies if the set is empty. -/
theorem saturation_density_tradeoff {n s : ℕ} (q L : ℕ)
    (C : AffineMonotone.Circuit (Input n 1) s) (maxOnly : MaxOnly C) (ε : ℝ)
    (gap : 2*ε < (n : ℝ)-(q : ℝ)) (approx : Approximates n 1 (fun w => eval C w C.output) ε)
    (lower : AssignmentLower n q L) :
    (permSaturators n (fun w => eval C w C.output)).card * L ≤
      2*n.factorial*(Nat.log 2 n.factorial+1) *
        (ScaledMaxPlus.compressionBudget (n*n) C.nonlinearGates.card+1) := by
  let N := n.factorial
  let A := (permSaturators n (fun w => eval C w C.output)).card
  let H := Nat.log 2 N+1
  let B := ScaledMaxPlus.compressionBudget (n*n) C.nonlinearGates.card
  change A*L ≤ 2*N*H*(B+1)
  by_cases none : A = 0
  · simp only [none, Nat.zero_mul, Nat.zero_le]
  let b := N/A+1
  have total : A ≤ N := permSaturators_card_le _ _
  have density : N ≤ b*A ∧ b*A ≤ 2*N := by
    dsimp only [b]
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (N/A) A]
    have split := Nat.div_add_mod N A
    have small := Nat.mod_lt N (Nat.pos_of_ne_zero none)
    omega
  have cost : L ≤ (b*H)*B + (b*H-1) :=
    dense_saturation_approx_assignment_lower_bound q L b C maxOnly ε gap approx density.1 lower
  have relaxed : L ≤ (b*H)*(B+1) := by
    rw [Nat.mul_add, Nat.mul_one]
    exact cost.trans (Nat.add_le_add_left (Nat.sub_le _ _) _)
  calc
    A*L ≤ A*((b*H)*(B+1)) := Nat.mul_le_mul_left _ relaxed
    _ = (b*A)*H*(B+1) := by ac_rfl
    _ ≤ 2*N*H*(B+1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ density.2)

end PEqualNP.ResolutionCover.Saturation

namespace PEqualNP.ResolutionCover.Saturation

open Assignment (Input Approximates BipartitePerfect AtMostMatched matrixWires
  matrix_assignment_caps matrix_inputWeights_true)
open MonotoneReal (inputWeights bitValue)

variable {n : ℕ}

/-- Add a positive bonus on a single assignment entry. -/
noncomputable def edgeBoost (F : (Input n 1 → ℝ) → ℝ) (δ : ℝ) (i j : Fin n)
    (w : Input n 1 → ℝ) : ℝ := F w + δ * w (0,(i,j))

theorem edgeBoost_approximates (F : (Input n 1 → ℝ) → ℝ) (δ : ℝ) (i j : Fin n)
    (nonnegative : 0 ≤ δ) (fExact : Approximates n 1 F 0) :
    Approximates n 1 (edgeBoost F δ i j) δ := by
  intro w binary
  obtain ⟨lower, P, upper⟩ := fExact w binary
  simp only [add_zero] at lower upper
  have gain : 0 ≤ δ*w (0,(i,j)) ∧ δ*w (0,(i,j)) ≤ δ := by
    rcases binary (0,(i,j)) with off | on
    · simp [off, nonnegative]
    · simp [on, nonnegative]
  refine ⟨fun Q => ?_, P, ?_⟩
  · have bound := lower Q
    unfold edgeBoost
    linarith only [bound, gain.1, nonnegative]
  · unfold edgeBoost
    linarith only [upper, gain.2]

private theorem exact_top_on_perfect (F : (Input n 1 → ℝ) → ℝ) (fExact : Approximates n 1 F 0)
    (x : Fin n × Fin n → Bool) (perfect : BipartitePerfect x) :
    F (inputWeights (matrixWires n 1) x) = (n : ℝ) := by
  have limited : AtMostMatched n x := by
    intro p
    simpa only [Fintype.card_fin] using (Finset.univ.filter (fun i : Fin n => x (i,p i) = true)).card_le_univ
  obtain ⟨lower, upper⟩ := matrix_assignment_caps n 1 n F 0 fExact x
  apply le_antisymm
  · simpa only [Nat.cast_one, one_mul, add_zero] using upper limited
  · simpa only [Nat.cast_one, one_mul, sub_zero] using lower perfect

theorem mem_edgeBoost_saturators (F : (Input n 1 → ℝ) → ℝ) (δ : ℝ) (i j : Fin n)
    (fExact : Approximates n 1 F 0) (positive : 0 < δ) (p : Equiv.Perm (Fin n)) :
    p ∈ permSaturators n (edgeBoost F δ i j) ↔ p i = j := by
  have perfect : BipartitePerfect (permMatrix p) := ⟨p, fun k => by simp [permMatrix]⟩
  have topPerfect : BipartitePerfect (fun _ : Fin n × Fin n => true) := ⟨Equiv.refl _, fun _ => rfl⟩
  have top : F (fun _ => 1) = (n : ℝ) := by
    simpa only [matrix_inputWeights_true] using exact_top_on_perfect F fExact _ topPerfect
  rw [mem_permSaturators]
  unfold edgeBoost
  rw [exact_top_on_perfect F fExact _ perfect, top]
  change (n : ℝ) + δ*bitValue (permMatrix p (i,j)) = (n : ℝ) + δ*1 ↔ p i = j
  by_cases same : p i = j
  · simp [permMatrix, bitValue, same]
  · have different : j ≠ p i := Ne.symm same
    have strict : (n : ℝ) ≠ (n : ℝ) + δ := ne_of_lt (lt_add_of_pos_right _ positive)
    simp [permMatrix, bitValue, same, different, strict]

/-- A specified column in one row accounts for exactly a `1/n` fraction of the permutations. -/
theorem edgeBoost_saturators_count (F : (Input n 1 → ℝ) → ℝ) (δ : ℝ) (i j : Fin n)
    (fExact : Approximates n 1 F 0) (positive : 0 < δ) :
    n.factorial = n*(permSaturators n (edgeBoost F δ i j)).card := by
  let sat := permSaturators n (edgeBoost F δ i j)
  have mem (p : Equiv.Perm (Fin n)) : p ∈ sat ↔ p i = j := mem_edgeBoost_saturators F δ i j fExact positive p
  let e : Equiv.Perm (Fin n) ≃ Fin n × ↥sat :=
    { toFun := fun p => (p i, ⟨p.trans (Equiv.swap (p i) j), (mem _).mpr (by simp)⟩)
      invFun := fun u => u.2.val.trans (Equiv.swap u.1 j)
      left_inv := by
        intro p
        apply Equiv.ext
        intro k
        exact Equiv.swap_apply_self (p i) j (p k)
      right_inv := by
        rintro ⟨k, p⟩
        have fixed : p.val i = j := (mem p.val).mp p.property
        have recovered : (p.val.trans (Equiv.swap k j)) i = k := by simp [fixed]
        apply Prod.ext recovered
        apply Subtype.ext
        apply Equiv.ext
        intro t
        change Equiv.swap ((p.val.trans (Equiv.swap k j)) i) j (Equiv.swap k j (p.val t)) = p.val t
        rw [recovered, Equiv.swap_apply_self] }
  simpa only [Fintype.card_perm, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] using Fintype.card_congr e

theorem edgeBoost_misses_some_permutation (F : (Input n 1 → ℝ) → ℝ) (δ : ℝ) (i j : Fin n)
    (fExact : Approximates n 1 F 0) (positive : 0 < δ) (nLarge : 2 ≤ n) :
    ∃ p, p ∉ permSaturators n (edgeBoost F δ i j) := by
  have : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by simp only [Fintype.card_fin]; omega)
  obtain ⟨k, different⟩ := exists_ne j
  refine ⟨Equiv.swap i k, ?_⟩
  rw [mem_edgeBoost_saturators F δ i j fExact positive]
  simpa using different

end PEqualNP.ResolutionCover.Saturation

namespace PEqualNP.ResolutionCover.SparseAssignment

open PEqualNP.Outside.L_meta_61145 (Triple Switch NoShort switch_exists)
open Assignment (Input specializeAffine specializeAffine_eval specializeAffine_output
  specializeAffine_maxOnly specializeAffine_nonlinearGates)
open AffineMonotone (Circuit MaxOnly eval)
open Saturation (AssignmentLower permSaturators)

variable {h z s : ℕ}

/-- Evaluation on the marked weights of the board, with all other weights zero. -/
noncomputable def onAssignmentWeights (hz : 0 < z) (K : Switch h z) (n : ℕ)
    (F : (↥(assignmentBoard hz K n) → ℝ) → ℝ) (w : Input n 1 → ℝ) : ℝ :=
  F (fun v => (assignmentProjection hz K n v).elim id w)

/-- Density can be measured entirely on the binary inputs supported on
distinct marked triples. The synthesis of the board is independent of the circuit. -/
theorem assignment_board_dense_saturation_maxima_lower (hz : 0 < z) (K : Switch h z)
    (n q L b : ℕ) (C : Circuit ↥(assignmentBoard hz K n) s) (maxOnly : MaxOnly C) (ε : ℝ)
    (gap : 2*ε < (n : ℝ)-(q : ℝ))
    (approx : BinaryWeights.Approximates (assignmentBoard hz K n) (fun w => eval C w C.output) ε)
    (density : n.factorial ≤ b*(permSaturators n
      (onAssignmentWeights hz K n (fun w => eval C w C.output))).card)
    (lower : AssignmentLower n q L) :
    let k := b*(Nat.log 2 n.factorial+1)
    L ≤ k * ScaledMaxPlus.compressionBudget (n*n) C.nonlinearGates.card + (k-1) := by
  let σ := assignmentProjection hz K n
  let D := specializeAffine C σ
  have same : (fun w => eval D w D.output) =
      onAssignmentWeights hz K n (fun w => eval C w C.output) := by
    funext w
    simpa only [D, specializeAffine_output, onAssignmentWeights] using
      specializeAffine_eval C σ w C.output
  have approxD : Assignment.Approximates n 1 (fun w => eval D w D.output) ε := by
    rw [same]
    exact assignment_approximates_of_board hz K n (fun w => eval C w C.output) ε approx
  have answer := Saturation.dense_saturation_approx_assignment_lower_bound q L b D
    (specializeAffine_maxOnly C σ maxOnly) ε gap approxD (by rwa [same]) lower
  simpa only [D, specializeAffine_nonlinearGates] using answer

/-- For every fixed incidence girth, the partial-saturation lower bound
applies to a quadratic-size family of degree-three perfect 3DM boards. -/
theorem degree_three_dense_saturation_family (h n q L : ℕ) (hTwo : 2 ≤ h)
    (lower : AssignmentLower n q L) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∃ (z : ℕ) (hz : 0 < z) (K : Switch h z),
      let B := assignmentBoard hz K n
      B.card ≤ (48*2^h+1)*n^2 ∧ NoShort h B ∧
      (∀ i j, (B.filter (fun r => r i = j)).card ≤ 3) ∧
      Nonempty (AssignmentCover hz K n) ∧
      ∀ (s b : ℕ) (C : Circuit ↥B s) (ε : ℝ), MaxOnly C →
        2*ε < (n : ℝ)-(q : ℝ) → BinaryWeights.Approximates B (fun w => eval C w C.output) ε →
        n.factorial ≤ b*(permSaturators n
          (onAssignmentWeights hz K n (fun w => eval C w C.output))).card →
        let k := b*(Nat.log 2 n.factorial+1)
        L ≤ k * ScaledMaxPlus.compressionBudget (n*n) C.nonlinearGates.card + (k-1) := by
  classical
  obtain ⟨z, hz, cap, ⟨K⟩⟩ := switch_exists h hTwo
  obtain ⟨card, girth, _, degree⟩ := assignment_board_geometry hz K n
  have size : (assignmentBoard hz K n).card ≤ (48*2^h+1)*n^2 := by
    rw [card, pow_two]
    exact Nat.mul_le_mul_right _ (by omega)
  exact ⟨z, hz, K, size, girth, degree,
    ⟨(assignmentCoverEquiv hz K n).symm (Equiv.refl (Fin n))⟩,
    fun _ b C ε maxOnly gap approx density =>
      assignment_board_dense_saturation_maxima_lower hz K n q L b C maxOnly ε gap approx density lower⟩

end PEqualNP.ResolutionCover.SparseAssignment
