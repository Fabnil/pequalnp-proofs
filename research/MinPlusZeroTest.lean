import MinPlusCircuit
import ResolutionWidthTripleCover

namespace PEqualNP.ResolutionCover.MinPlus

open PEqualNP.CircuitLowerBounds (GateOp)
open PEqualNP.MetaComplexity (FanInTwo Monotone2)
open PEqualNP.MetaComplexity.NestedCover (ReadsBack gateAt)
open PEqualNP.Outside.L_meta_61135 (Admissible)
open PEqualNP.Outside.L_meta_61135.Compiler (input)
open PEqualNP.Outside.L_meta_61135.Inputs (wire_prefix)

private abbrev BoolGate := PEqualNP.CircuitLowerBounds.Gate
private abbrev BoolCircuit := PEqualNP.CircuitLowerBounds.Circuit

variable {V : Type} {s n : ℕ}

/-- A fan-in-two Boolean AND/OR circuit for a decision problem, with constants available. -/
def MonotoneDecides {n : ℕ} (s : ℕ) (f : (Fin n → Bool) → Prop) : Prop :=
  ∃ C : BoolCircuit, Admissible n s C ∧ Monotone2 C ∧
    ∀ X, C.eval (input X) = true ↔ f X

/-- Allowed rows have cost zero, and all other rows have cost one. -/
noncomputable def zeroCosts (allowed : V → Bool) (v : V) : ℝ :=
  if allowed v then 0 else 1

private theorem zeroCosts_nonneg (allowed : V → Bool) (v : V) : 0 ≤ zeroCosts allowed v := by
  unfold zeroCosts
  split
  · exact le_rfl
  · exact zero_le_one

private theorem min_eq_zero_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min a b = 0 ↔ a = 0 ∨ b = 0 := by
  constructor
  · intro zero
    rcases le_total a b with ordered | ordered
    · exact Or.inl (by simpa only [min_eq_left ordered] using zero)
    · exact Or.inr (by simpa only [min_eq_right ordered] using zero)
  · rintro (rfl | rfl)
    · exact min_eq_left hb
    · exact min_eq_right ha

private def route (p : Bool ⊕ Fin n) : ℕ :=
  p.elim (fun b => n + b.toNat) Fin.val

private theorem route_lt (p : Bool ⊕ Fin n) : route p < n+2 := by
  rcases p with (b | i)
  · cases b <;> simp [route]
  · have bound := i.isLt
    change i.val < n+2
    omega

private theorem input_length (X : Fin n → Bool) : (input X).length = n+2 := by
  simp [input]

private theorem input_read (X : Fin n → Bool) (p : Bool ⊕ Fin n) :
    (input X).getD (route p) false = p.elim id X := by
  rcases p with (b | i)
  · change (List.ofFn X ++ [false, true]).getD (n+b.toNat) false = b
    rw [List.getD_append_right _ _ _ _ (by simp), List.length_ofFn, Nat.add_sub_cancel_left]
    cases b <;> rfl
  · change (List.ofFn X ++ [false, true]).getD i.val false = X i
    rw [List.getD_append _ _ _ _ (by simp), List.getD_eq_getElem _ _ (by simp),
      List.getElem_ofFn]

private def compileGate (C : Circuit V s) (σ : V → Bool ⊕ Fin n) (g : Fin s) : BoolGate :=
  match C.gates g with
  | .input v => ⟨.or, [route (σ v)]⟩
  | .constant k => ⟨if k = 0 then .and else .or, []⟩
  | .minimum l r => ⟨.or, [n+2+l.val, n+2+r.val]⟩
  | .add l r => ⟨.and, [n+2+l.val, n+2+r.val]⟩

private theorem compileGate_reads (C : Circuit V s) (σ : V → Bool ⊕ Fin n)
    (g : Fin s) (p : ℕ) (read : p ∈ (compileGate C σ g).inputs) : p < n+2+g.val := by
  cases gate : C.gates g with
  | input v =>
    simp [compileGate, gate] at read
    subst p
    exact (route_lt (σ v)).trans_le (Nat.le_add_right _ _)
  | constant k => simp [compileGate, gate] at read
  | minimum l r =>
    simp [compileGate, gate] at read
    rcases read with rfl | rfl
    · exact Nat.add_lt_add_left l.isLt _
    · exact Nat.add_lt_add_left r.isLt _
  | add l r =>
    simp [compileGate, gate] at read
    rcases read with rfl | rfl
    · exact Nat.add_lt_add_left l.isLt _
    · exact Nat.add_lt_add_left r.isLt _

/-- Compile each min-plus gate to one AND or OR gate. -/
def Circuit.zeroTest (C : Circuit V s) (σ : V → Bool ⊕ Fin n) : BoolCircuit :=
  ⟨List.ofFn (compileGate C σ), n+2+C.output.val⟩

@[simp] theorem Circuit.zeroTest_size (C : Circuit V s) (σ : V → Bool ⊕ Fin n) :
    (C.zeroTest σ).size = s := by
  simp [Circuit.zeroTest, PEqualNP.CircuitLowerBounds.Circuit.size]

private theorem zeroTest_gate (C : Circuit V s) (σ : V → Bool ⊕ Fin n) (g : Fin s) :
    gateAt (C.zeroTest σ) g.val = compileGate C σ g := by
  have before : g.val < (C.zeroTest σ).gates.length := by
    simpa only [Circuit.zeroTest, List.length_ofFn] using g.isLt
  unfold gateAt
  rw [List.getD_eq_getElem _ _ before]
  simp only [Circuit.zeroTest, List.getElem_ofFn]

private theorem zeroTest_readsBack (C : Circuit V s) (σ : V → Bool ⊕ Fin n) :
    ReadsBack (n+2) (C.zeroTest σ) := by
  intro j before p read
  have bound : j < s := by simpa only [Circuit.zeroTest, List.length_ofFn] using before
  exact compileGate_reads C σ ⟨j,bound⟩ p (by simpa only [zeroTest_gate C σ ⟨j,bound⟩] using read)

private theorem zeroTest_mono (C : Circuit V s) (σ : V → Bool ⊕ Fin n) :
    Monotone2 (C.zeroTest σ) := by
  intro gate found
  change gate ∈ List.ofFn (compileGate C σ) at found
  obtain ⟨g, rfl⟩ := List.mem_ofFn.mp found
  cases source : C.gates g with
  | constant k =>
    by_cases zero : k = 0 <;> simp [compileGate, source, zero]
  | input v => simp [compileGate, source]
  | minimum l r => simp [compileGate, source]
  | add l r => simp [compileGate, source]

private def run (gs : List BoolGate) (x : List Bool) : List Bool :=
  (PEqualNP.CircuitLowerBounds.Circuit.mk gs 0).wires x

private theorem run_append (pre post : List BoolGate) (x : List Bool) :
    run (pre ++ post) x = run post (run pre x) := by
  simp [run, PEqualNP.CircuitLowerBounds.Circuit.wires, List.foldl_append]

private theorem run_length (gs : List BoolGate) (x : List Bool) :
    (run gs x).length = x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp [run, PEqualNP.CircuitLowerBounds.Circuit.wires]
  | cons g gs ih =>
    change (run gs (x ++ [g.op.eval (g.inputs.map fun p => x.getD p false)])).length = _
    rw [ih]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

private theorem wire_at_gate (C : BoolCircuit) (x : List Bool) (j : ℕ)
    (before : j < C.gates.length) (live : ∀ p ∈ (gateAt C j).inputs, p < x.length+j) :
    (C.wires x).getD (x.length+j) false =
      (gateAt C j).op.eval ((gateAt C j).inputs.map fun p => (C.wires x).getD p false) := by
  let g := gateAt C j
  let tail := C.gates.drop (j+1)
  let prior := run (C.gates.take j) x
  let y := g.op.eval (g.inputs.map fun p => prior.getD p false)
  have split : C.gates = C.gates.take j ++ (g :: tail) := by
    change C.gates = C.gates.take j ++ (gateAt C j :: C.gates.drop (j+1))
    rw [gateAt, List.getD_eq_getElem _ _ before, List.cons_getElem_drop_succ,
      List.take_append_drop]
  have full : C.wires x = run tail (prior ++ [y]) := by
    change run C.gates x = _
    exact (congrArg (fun gs => run gs x) split).trans
      ((run_append _ _ x).trans rfl)
  have length : prior.length = x.length+j := by
    simp [prior,run_length, Nat.min_eq_left before.le]
  have new : (C.wires x).getD (x.length+j) false = y := by
    rw [full, ← length]
    calc
      _ = (prior ++ [y]).getD prior.length false := wire_prefix ⟨tail,0⟩ _ (by simp)
      _ = _ := by simp
  rw [new]
  apply congrArg g.op.eval
  apply List.map_congr_left
  intro p used
  have livePrior : p < prior.length := by rw [length]; exact live p used
  have liveExtended : p < (prior ++ [y]).length := by
    simpa using livePrior.trans (Nat.lt_succ_self prior.length)
  rw [full]
  exact (List.getD_append _ _ _ _ livePrior).symm.trans
    (wire_prefix ⟨tail,0⟩ _ liveExtended).symm

/-- The Boolean wire of each gate reports whether the corresponding cost is zero. -/
theorem Circuit.zeroTest_eval (C : Circuit V s) (σ : V → Bool ⊕ Fin n)
    (X : Fin n → Bool) (g : Fin s) :
    ((C.zeroTest σ).wires (input X)).getD (n+2+g.val) false = true ↔
      C.eval (zeroCosts (fun v => (σ v).elim id X)) g = 0 := by
  let x : V → ℝ := zeroCosts (fun v => (σ v).elim id X)
  change _ ↔ C.eval x g = 0
  have before : g.val < (C.zeroTest σ).gates.length := by
    simpa only [Circuit.zeroTest, List.length_ofFn] using g.isLt
  have live : ∀ p ∈ (gateAt (C.zeroTest σ) g.val).inputs, p < (input X).length+g.val := by
    rw [input_length X, zeroTest_gate C σ g]
    exact compileGate_reads C σ g
  have childEval (a : Fin g.val) :
      ((C.zeroTest σ).wires (input X)).getD (n+2+a.val) false = true ↔
        C.eval x (child g a) = 0 :=
    C.zeroTest_eval σ X (child g a)
  have step := wire_at_gate (C.zeroTest σ) (input X) g.val before live
  rw [input_length X, zeroTest_gate C σ g] at step
  rw [step, Circuit.eval.eq_def C x g]
  cases gate : C.gates g with
  | input v =>
    simp only [compileGate, gate, GateOp.eval, List.map_cons, List.map_nil,
      List.any_cons, List.any_nil, id_eq, Bool.or_false]
    rw [wire_prefix _ _ (by rw [input_length]; exact route_lt _), input_read]
    cases bit : (σ v).elim id X <;> simp [x,zeroCosts,bit]
  | constant k =>
    by_cases zero : k = 0 <;> simp [compileGate, gate, zero, GateOp.eval]
  | minimum l r =>
    simp only [compileGate, gate, GateOp.eval, List.map_cons, List.map_nil,
      List.any_cons, List.any_nil, id_eq, Bool.or_false, Bool.or_eq_true]
    rw [childEval l, childEval r]
    exact (min_eq_zero_of_nonneg
      (C.eval_nonneg x (zeroCosts_nonneg _) (child g l))
      (C.eval_nonneg x (zeroCosts_nonneg _) (child g r))).symm
  | add l r =>
    simp only [compileGate, gate, GateOp.eval, List.map_cons, List.map_nil,
      List.all_cons, List.all_nil, id_eq, Bool.and_true, Bool.and_eq_true_iff]
    rw [childEval l, childEval r]
    exact (add_eq_zero_iff_of_nonneg
      (C.eval_nonneg x (zeroCosts_nonneg _) (child g l))
      (C.eval_nonneg x (zeroCosts_nonneg _) (child g r))).symm
termination_by g.val
decreasing_by exact child_lt _ _

/-- The zero-cost predicate under any constant-or-input projection has a
monotone Boolean circuit of size at most the size of the min-plus circuit. -/
theorem monotone_decides_zero (C : Circuit V s) (σ : V → Bool ⊕ Fin n) :
    MonotoneDecides s (fun X => C.eval (zeroCosts (fun v => (σ v).elim id X)) C.output = 0) := by
  have mono := zeroTest_mono C σ
  have fan : FanInTwo (C.zeroTest σ) := by
    intro g member
    obtain ⟨basis,arity⟩ := mono g member
    have allowed : g.op = .and ∨ g.op = .or := by simpa using basis
    exact ⟨by rcases allowed with h | h <;> simp [h],arity⟩
  refine ⟨C.zeroTest σ, ⟨fan,zeroTest_readsBack C σ,?_,(C.zeroTest_size σ).le⟩,mono,?_⟩
  · change n+2+C.output.val < n+2+(C.zeroTest σ).size
    rw [C.zeroTest_size σ]
    exact Nat.add_lt_add_left C.output.isLt _
  · exact fun X => C.zeroTest_eval σ X C.output

end PEqualNP.ResolutionCover.MinPlus
