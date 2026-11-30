import MinPlusZeroTest
import MinPlusScaledEvaluation

namespace PEqualNP.ResolutionCover.MinPlus

open PEqualNP.CircuitLowerBounds (GateOp)
open PEqualNP.MetaComplexity (FanInTwo Monotone2)
open PEqualNP.MetaComplexity.NestedCover (ReadsBack gateAt)
open PEqualNP.Outside.L_meta_61135 (Admissible)
open PEqualNP.Outside.L_meta_61135.Compiler (input)
open PEqualNP.Outside.L_meta_61135.Inputs (wire_prefix)

private abbrev BoolGate := PEqualNP.CircuitLowerBounds.Gate
private abbrev BoolCircuit := PEqualNP.CircuitLowerBounds.Circuit

variable {V : Type} {s n k : ℕ}

private structure InputWeights (V : Type) where
  lo : V → ℕ
  hi : V → ℕ

private def InputWeights.cost (weights : InputWeights V) (σ : V → Bool ⊕ Fin n)
    (X : Fin n → Bool) (v : V) : ℕ :=
  if (σ v).elim id X then weights.lo v else weights.hi v

private def Circuit.natCost (C : Circuit V s) (costs : V → ℕ) (g : Fin s) : ℕ :=
  match C.gates g with
  | .input v => costs v
  | .constant a => a
  | .minimum l r => min (C.natCost costs (child g l)) (C.natCost costs (child g r))
  | .add l r => C.natCost costs (child g l) + C.natCost costs (child g r)
termination_by g.val
decreasing_by all_goals exact child_lt _ _

private theorem Circuit.eval_eq_natCost (C : Circuit V s) (costs : V → ℕ) (g : Fin s) :
    C.eval (fun v => (costs v : ℝ)) g = (C.natCost costs g : ℝ) := by
  rw [Circuit.eval.eq_def, Circuit.natCost.eq_def]
  cases source : C.gates g with
  | input v => rfl
  | constant a => rfl
  | minimum l r =>
    change min (C.eval (fun v => (costs v : ℝ)) (child g l)) (C.eval (fun v => (costs v : ℝ)) (child g r)) =
      ((min (C.natCost costs (child g l)) (C.natCost costs (child g r)) : ℕ) : ℝ)
    rw [C.eval_eq_natCost costs (child g l), C.eval_eq_natCost costs (child g r), Nat.cast_min]
  | add l r =>
    change C.eval (fun v => (costs v : ℝ)) (child g l) + C.eval (fun v => (costs v : ℝ)) (child g r) =
      ((C.natCost costs (child g l) + C.natCost costs (child g r) : ℕ) : ℝ)
    rw [C.eval_eq_natCost costs (child g l), C.eval_eq_natCost costs (child g r), Nat.cast_add]
termination_by g.val
decreasing_by all_goals exact child_lt _ _

private abbrev Block (k : ℕ) := Fin (k+1) × Fin (k+1) × Fin 2
private abbrev gateCount (s k : ℕ) := s * ((k+1)*((k+1)*2))

private def blockIndex (k : ℕ) : Block k ≃ Fin ((k+1)*((k+1)*2)) :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

private def gateIndex (s k : ℕ) : Fin s × Block k ≃ Fin (gateCount s k) :=
  (Equiv.prodCongr (Equiv.refl _) (blockIndex k)).trans finProdFinEquiv

private def slot (g : Fin s) (t j : Fin (k+1)) (b : Fin 2) : Fin (gateCount s k) :=
  gateIndex s k (g,t,j,b)

private def signal (n : ℕ) (g : Fin s) (t j : Fin (k+1)) (b : Fin 2) : ℕ :=
  n+2+(slot g t j b).val

private def thresholdSignal (n : ℕ) (g : Fin s) (t : Fin (k+1)) : ℕ :=
  signal n g t (Fin.last k) 1

private theorem pack_left_lt {a b : ℕ} {u v : Fin a} (earlier : u.val < v.val)
    (i j : Fin b) : (finProdFinEquiv (u,i)).val < (finProdFinEquiv (v,j)).val := by
  change i.val + b * u.val < j.val + b * v.val
  have gap := Nat.mul_le_mul_left b (show u.val+1 ≤ v.val from earlier)
  rw [Nat.mul_add, Nat.mul_one] at gap
  have inside := i.isLt
  omega

private theorem pack_right_lt {a b : ℕ} (u : Fin a) {i j : Fin b}
    (earlier : i.val < j.val) : (finProdFinEquiv (u,i)).val < (finProdFinEquiv (u,j)).val :=
  Nat.add_lt_add_right earlier _

private theorem signal_gate_lt {g g' : Fin s} (earlier : g.val < g'.val)
    (t j t' j' : Fin (k+1)) (b b' : Fin 2) : signal n g t j b < signal n g' t' j' b' :=
  Nat.add_lt_add_left (pack_left_lt earlier (blockIndex k (t,j,b)) (blockIndex k (t',j',b'))) _

private theorem signal_split_lt (g : Fin s) (t : Fin (k+1)) {i j : Fin (k+1)}
    (earlier : i.val < j.val) (b b' : Fin 2) : signal n g t i b < signal n g t j b' :=
  Nat.add_lt_add_left (pack_right_lt g (pack_right_lt t (pack_left_lt earlier b b'))) _

private theorem signal_phase_lt (g : Fin s) (t j : Fin (k+1)) :
    signal n g t j 0 < signal n g t j 1 :=
  Nat.add_lt_add_left (pack_right_lt g (pack_right_lt t (pack_right_lt j (by decide)))) _

private def sourceWire (p : Bool ⊕ Fin n) : ℕ :=
  p.elim (fun b => n+b.toNat) Fin.val

private theorem sourceWire_lt (p : Bool ⊕ Fin n) : sourceWire p < n+2 := by
  rcases p with (b | i)
  · cases b <;> simp [sourceWire]
  · have below := i.isLt
    change i.val < n+2
    omega

private theorem sourceWire_value (X : Fin n → Bool) (p : Bool ⊕ Fin n) :
    (input X).getD (sourceWire p) false = p.elim id X := by
  rcases p with (b | i)
  · change (List.ofFn X ++ [false,true]).getD (n+b.toNat) false = b
    rw [List.getD_append_right _ _ _ _ (by simp), List.length_ofFn, Nat.add_sub_cancel_left]
    cases b <;> rfl
  · change (List.ofFn X ++ [false,true]).getD i.val false = X i
    rw [List.getD_append _ _ _ _ (by simp), List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

private def remainder (t j : Fin (k+1)) : Fin (k+1) :=
  ⟨t.val-j.val, (Nat.sub_le _ _).trans_lt t.isLt⟩

private def previous (j : Fin (k+1)) : Fin (k+1) :=
  ⟨j.val-1, (Nat.sub_le _ _).trans_lt j.isLt⟩

private theorem previous_lt {j : Fin (k+1)} (positive : j.val ≠ 0) :
    (previous j).val < j.val := by
  change j.val-1 < j.val
  omega

private def sourceAtThreshold (p : Bool ⊕ Fin n) (lo hi t : ℕ) : Bool ⊕ Fin n :=
  if hi ≤ t then .inl true else if lo ≤ t then p else .inl false

private theorem sourceAtThreshold_value (X : Fin n → Bool) (p : Bool ⊕ Fin n)
    {lo hi t : ℕ} (ordered : lo ≤ hi) : (sourceAtThreshold p lo hi t).elim id X = true ↔
      (if p.elim id X then lo else hi) ≤ t := by
  by_cases high : hi ≤ t
  · have low : lo ≤ t := ordered.trans high
    rw [sourceAtThreshold, ite_eq_left high]
    cases p.elim id X
    · simp [high]
    · simp [low]
  · by_cases low : lo ≤ t
    · rw [sourceAtThreshold, ite_eq_right high, ite_eq_left low]
      cases p.elim id X
      · simp [high]
      · simp [low]
    · rw [sourceAtThreshold, ite_eq_right high, ite_eq_right low]
      cases p.elim id X
      · simp [high]
      · simp [low]

private def termGate (C : Circuit V s) (σ : V → Bool ⊕ Fin n) (weights : InputWeights V) (g : Fin s)
    (t j : Fin (k+1)) : BoolGate :=
  match C.gates g with
  | .input v => ⟨.or, [sourceWire (sourceAtThreshold (σ v) (weights.lo v) (weights.hi v) t.val)]⟩
  | .constant a => ⟨if a ≤ t.val then .and else .or, []⟩
  | .minimum l r =>
    ⟨.or, [thresholdSignal n (child g l) t, thresholdSignal n (child g r) t]⟩
  | .add l r =>
    if j.val ≤ t.val then
      ⟨.and, [thresholdSignal n (child g l) j, thresholdSignal n (child g r) (remainder t j)]⟩
    else ⟨.or, []⟩

private def prefixGate (n : ℕ) (g : Fin s) (t j : Fin (k+1)) : BoolGate :=
  ⟨.or, if j.val=0 then [signal n g t j 0]
    else [signal n g t j 0, signal n g t (previous j) 1]⟩

private def compiledGate (C : Circuit V s) (σ : V → Bool ⊕ Fin n) (weights : InputWeights V) (g : Fin s)
    (t j : Fin (k+1)) (b : Fin 2) : BoolGate :=
  if b=0 then termGate C σ weights g t j else prefixGate n g t j

private theorem compiledGate_reads (C : Circuit V s) (σ : V → Bool ⊕ Fin n) (weights : InputWeights V) (g : Fin s)
    (t j : Fin (k+1)) (b : Fin 2) (p : ℕ) (read : p ∈ (compiledGate C σ weights g t j b).inputs) :
    p < signal n g t j b := by
  fin_cases b
  · cases source : C.gates g with
    | input v =>
      simp [compiledGate,termGate,source] at read
      rw [read]
      exact (sourceWire_lt _).trans_le (Nat.le_add_right _ _)
    | constant a => simp [compiledGate,termGate,source] at read
    | minimum l r =>
      simp [compiledGate,termGate,source] at read
      rcases read with rfl | rfl
      · exact signal_gate_lt (child_lt g l) _ _ _ _ _ _
      · exact signal_gate_lt (child_lt g r) _ _ _ _ _ _
    | add l r =>
      by_cases fit : j.val ≤ t.val
      · simp [compiledGate,termGate,source,fit] at read
        rcases read with rfl | rfl
        · exact signal_gate_lt (child_lt g l) _ _ _ _ _ _
        · exact signal_gate_lt (child_lt g r) _ _ _ _ _ _
      · simp [compiledGate,termGate,source,fit] at read
  · by_cases first : j.val=0
    · simp [compiledGate,prefixGate,first] at read
      rw [read]
      exact signal_phase_lt g t j
    · simp [compiledGate,prefixGate,first] at read
      rcases read with rfl | rfl
      · exact signal_phase_lt g t j
      · exact signal_split_lt g t (previous_lt first) 1 1

private theorem compiledGate_mono (C : Circuit V s) (σ : V → Bool ⊕ Fin n) (weights : InputWeights V) (g : Fin s)
    (t j : Fin (k+1)) (b : Fin 2) :
    (compiledGate C σ weights g t j b).op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧
      (compiledGate C σ weights g t j b).inputs.length ≤ 2 := by
  fin_cases b
  · cases source : C.gates g with
    | input v => simp [compiledGate,termGate,source]
    | constant a => by_cases fit : a ≤ t.val <;> simp [compiledGate,termGate,source,fit]
    | minimum l r => simp [compiledGate,termGate,source]
    | add l r => by_cases fit : j.val ≤ t.val <;> simp [compiledGate,termGate,source,fit]
  · by_cases first : j.val=0 <;> simp [compiledGate,prefixGate,first]

/-- Build a shared Boolean DAG with one threshold state per arithmetic gate and each bound
up to `k`. Addition tests every possible split of a bound with AND, then takes their OR. -/
private def buildThresholdTest (C : Circuit V s) (σ : V → Bool ⊕ Fin n)
    (weights : InputWeights V) (k : ℕ) : BoolCircuit :=
  ⟨List.ofFn fun i : Fin (gateCount s k) =>
      let p := (gateIndex s k).symm i
      compiledGate C σ weights p.1 p.2.1 p.2.2.1 p.2.2.2,
    thresholdSignal n C.output (Fin.last k)⟩

private theorem thresholdTest_length (C : Circuit V s) (σ : V → Bool ⊕ Fin n)
    (weights : InputWeights V) (k : ℕ) :
    (buildThresholdTest C σ weights k).gates.length = gateCount s k := by
  simp [buildThresholdTest]

private theorem buildThresholdTest_size (C : Circuit V s) (σ : V → Bool ⊕ Fin n)
    (weights : InputWeights V) (k : ℕ) :
    (buildThresholdTest C σ weights k).size = 2*s*(k+1)^2 := by
  change (buildThresholdTest C σ weights k).gates.length = _
  rw [thresholdTest_length]
  ring

/-- Compile the threshold for inputs that cost zero when allowed and one otherwise. -/
def Circuit.thresholdTest (C : Circuit V s) (σ : V → Bool ⊕ Fin n) (k : ℕ) : BoolCircuit :=
  buildThresholdTest C σ ⟨fun _ => 0, fun _ => 1⟩ k

@[simp] theorem Circuit.thresholdTest_size (C : Circuit V s) (σ : V → Bool ⊕ Fin n) (k : ℕ) :
    (C.thresholdTest σ k).size = 2*s*(k+1)^2 :=
  buildThresholdTest_size C σ ⟨fun _ => 0, fun _ => 1⟩ k

private theorem thresholdTest_gate (C : Circuit V s) (σ : V → Bool ⊕ Fin n) (weights : InputWeights V)
    (g : Fin s) (t j : Fin (k+1)) (b : Fin 2) :
    gateAt (buildThresholdTest C σ weights k) (slot g t j b).val = compiledGate C σ weights g t j b := by
  have before : (slot g t j b).val < (buildThresholdTest C σ weights k).gates.length := by
    rw [thresholdTest_length]
    exact (slot g t j b).isLt
  unfold gateAt
  rw [List.getD_eq_getElem _ _ before]
  simp only [buildThresholdTest, List.getElem_ofFn]
  change (let p := (gateIndex s k).symm (gateIndex s k (g,t,j,b))
    compiledGate C σ weights p.1 p.2.1 p.2.2.1 p.2.2.2) = _
  rw [Equiv.symm_apply_apply]

private theorem thresholdTest_readsBack (C : Circuit V s) (σ : V → Bool ⊕ Fin n) (weights : InputWeights V) (k : ℕ) :
    ReadsBack (n+2) (buildThresholdTest C σ weights k) := by
  intro j before p read
  have inside : j < gateCount s k := by simpa only [thresholdTest_length] using before
  obtain ⟨⟨g,t,i,b⟩, atGate⟩ := (gateIndex s k).surjective ⟨j,inside⟩
  have index : (slot g t i b).val = j := congrArg Fin.val atGate
  rw [← index, thresholdTest_gate] at read
  rw [← index]
  exact compiledGate_reads C σ weights g t i b p read

private theorem thresholdTest_mono (C : Circuit V s) (σ : V → Bool ⊕ Fin n) (weights : InputWeights V) (k : ℕ) :
    Monotone2 (buildThresholdTest C σ weights k) := by
  intro gate found
  change gate ∈ List.ofFn _ at found
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp found
  exact compiledGate_mono C σ weights ((gateIndex s k).symm i).1 _ _ _

private def run (gs : List BoolGate) (x : List Bool) : List Bool :=
  (PEqualNP.CircuitLowerBounds.Circuit.mk gs 0).wires x

private theorem run_length (gs : List BoolGate) (x : List Bool) :
    (run gs x).length = x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp [run, PEqualNP.CircuitLowerBounds.Circuit.wires]
  | cons g gs ih =>
    change (run gs (x ++ [g.op.eval (g.inputs.map fun p => x.getD p false)])).length = _
    rw [ih]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

private theorem wire_at_gate (D : BoolCircuit) (x : List Bool) (j : ℕ)
    (before : j < D.gates.length) (live : ∀ p ∈ (gateAt D j).inputs, p < x.length+j) :
    (D.wires x).getD (x.length+j) false =
      (gateAt D j).op.eval ((gateAt D j).inputs.map fun p => (D.wires x).getD p false) := by
  let gate := gateAt D j
  let rest := D.gates.drop (j+1)
  let prior := run (D.gates.take j) x
  let value := gate.op.eval (gate.inputs.map fun p => prior.getD p false)
  have split : D.gates = D.gates.take j ++ (gate :: rest) := by
    change D.gates = D.gates.take j ++ (gateAt D j :: D.gates.drop (j+1))
    rw [gateAt, List.getD_eq_getElem _ _ before, List.cons_getElem_drop_succ, List.take_append_drop]
  have full : D.wires x = run rest (prior ++ [value]) := by
    change run D.gates x = _
    rw [show run D.gates x = run (D.gates.take j ++ (gate :: rest)) x from
      congrArg (fun gs => run gs x) split]
    simp only [run, PEqualNP.CircuitLowerBounds.Circuit.wires, List.foldl_append]
    rfl
  have length : prior.length = x.length+j := by simp [prior,run_length, Nat.min_eq_left before.le]
  have now : (D.wires x).getD (x.length+j) false = value := by
    rw [full, ← length]
    calc
      _ = (prior ++ [value]).getD prior.length false := wire_prefix ⟨rest,0⟩ _ (by simp)
      _ = _ := by simp
  rw [now]
  apply congrArg gate.op.eval
  apply List.map_congr_left
  intro p used
  have within : p < prior.length := by rw [length]; exact live p used
  have extended : p < (prior ++ [value]).length := by
    simpa using within.trans (Nat.lt_succ_self prior.length)
  rw [full]
  exact (List.getD_append _ _ _ _ within).symm.trans (wire_prefix ⟨rest,0⟩ _ extended).symm

private def wireValue (C : Circuit V s) (σ : V → Bool ⊕ Fin n) (weights : InputWeights V) (k : ℕ)
    (X : Fin n → Bool) (p : ℕ) : Bool :=
  ((buildThresholdTest C σ weights k).wires (input X)).getD p false

private theorem wireValue_source (C : Circuit V s) (σ : V → Bool ⊕ Fin n) (weights : InputWeights V) (k : ℕ)
    (X : Fin n → Bool) (p : Bool ⊕ Fin n) :
    wireValue C σ weights k X (sourceWire p) = p.elim id X := by
  rw [wireValue, wire_prefix _ _ (by simpa [input] using sourceWire_lt p), sourceWire_value]

private theorem wireValue_step (C : Circuit V s) (σ : V → Bool ⊕ Fin n) (weights : InputWeights V)
    (X : Fin n → Bool) (g : Fin s) (t j : Fin (k+1)) (b : Fin 2) :
    wireValue C σ weights k X (signal n g t j b) =
      (compiledGate C σ weights g t j b).op.eval
        ((compiledGate C σ weights g t j b).inputs.map (wireValue C σ weights k X)) := by
  have before : (slot g t j b).val < (buildThresholdTest C σ weights k).gates.length := by
    rw [thresholdTest_length]
    exact (slot g t j b).isLt
  have length : (input X).length = n+2 := by simp [input]
  have live : ∀ p ∈ (gateAt (buildThresholdTest C σ weights k) (slot g t j b).val).inputs,
      p < (input X).length + (slot g t j b).val := by
    rw [thresholdTest_gate, length]
    exact compiledGate_reads C σ weights g t j b
  have step := wire_at_gate (buildThresholdTest C σ weights k) (input X) (slot g t j b).val before live
  rw [length, thresholdTest_gate] at step
  exact step

private theorem prefix_true_iff (C : Circuit V s) (σ : V → Bool ⊕ Fin n)
    (weights : InputWeights V) (X : Fin n → Bool) (g : Fin s) (t j : Fin (k+1)) :
    wireValue C σ weights k X (signal n g t j 1) = true ↔
      ∃ i : Fin (k+1), i.val ≤ j.val ∧ wireValue C σ weights k X (signal n g t i 0) = true := by
  rw [wireValue_step]
  have one_ne_zero : (1 : Fin 2) ≠ 0 := by decide
  by_cases first : j.val=0
  · simp only [compiledGate, one_ne_zero, ite_false, prefixGate, first, ite_true,
      List.map_cons, List.map_nil, GateOp.eval, List.any_cons, List.any_nil, id_eq, Bool.or_false]
    refine ⟨fun term => ⟨j,first.le,term⟩, ?_⟩
    rintro ⟨i,order,term⟩
    have equal : i=j := Fin.ext (by omega)
    simpa only [equal] using term
  · simp only [compiledGate, one_ne_zero, ite_false, prefixGate, first,
      List.map_cons, List.map_nil, GateOp.eval, List.any_cons, List.any_nil, id_eq,
      Bool.or_false, Bool.or_eq_true]
    rw [prefix_true_iff C σ weights X g t (previous j)]
    constructor
    · rintro (current | ⟨i,order,term⟩)
      · exact ⟨j,le_rfl,current⟩
      · exact ⟨i,order.trans (previous_lt first).le,term⟩
    · rintro ⟨i,order,term⟩
      by_cases equal : i=j
      · exact Or.inl (by simpa only [equal] using term)
      · refine Or.inr ⟨i,?_,term⟩
        have different : i.val≠j.val := fun same => equal (Fin.ext same)
        change i.val ≤ j.val-1
        omega
termination_by j.val
decreasing_by exact previous_lt first

private theorem threshold_true_iff_exists (C : Circuit V s) (σ : V → Bool ⊕ Fin n) (weights : InputWeights V)
    (X : Fin n → Bool) (g : Fin s) (t : Fin (k+1)) :
    wireValue C σ weights k X (thresholdSignal n g t) = true ↔
      ∃ j : Fin (k+1), wireValue C σ weights k X (signal n g t j 0) = true := by
  exact (prefix_true_iff C σ weights X g t (Fin.last k)).trans
    ⟨fun ⟨j,_,good⟩ => ⟨j,good⟩, fun ⟨j,good⟩ => ⟨j,Nat.le_of_lt_succ j.isLt,good⟩⟩

private theorem exists_fin_iff {p : Prop} (k : ℕ) : (∃ _ : Fin (k+1), p) ↔ p :=
  ⟨fun ⟨_,fit⟩ => fit, fun fit => ⟨0,fit⟩⟩

private theorem threshold_eval_nat (C : Circuit V s) (σ : V → Bool ⊕ Fin n)
    (weights : InputWeights V) (ordered : ∀ v, weights.lo v ≤ weights.hi v)
    (X : Fin n → Bool) (g : Fin s) (t : Fin (k+1)) :
    wireValue C σ weights k X (thresholdSignal n g t) = true ↔
      C.natCost (weights.cost σ X) g ≤ t.val := by
  let costs := weights.cost σ X
  change _ ↔ C.natCost costs g ≤ _
  have earlier (a : Fin g.val) (u : Fin (k+1)) :
      wireValue C σ weights k X (thresholdSignal n (child g a) u) = true ↔
        C.natCost costs (child g a) ≤ u.val := threshold_eval_nat C σ weights ordered X (child g a) u
  rw [threshold_true_iff_exists, Circuit.natCost.eq_def]
  cases source : C.gates g with
  | input v =>
    simp_rw [wireValue_step C σ weights X g t _ 0, compiledGate, termGate, source]
    simp only [ite_true, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq,
      Bool.or_false, wireValue_source, exists_fin_iff]
    exact sourceAtThreshold_value X (σ v) (ordered v)
  | constant a =>
    by_cases fit : a ≤ t.val <;>
      simp [wireValue_step C σ weights X g t _ 0,compiledGate,termGate,source,fit,GateOp.eval]
  | minimum l r =>
    simp_rw [wireValue_step C σ weights X g t _ 0, compiledGate, termGate, source]
    simp only [ite_true, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq,
      Bool.or_false, Bool.or_eq_true, earlier, exists_fin_iff, min_le_iff]
  | add l r =>
    have split (j : Fin (k+1)) : wireValue C σ weights k X (signal n g t j 0) = true ↔
        j.val ≤ t.val ∧ C.natCost costs (child g l) ≤ j.val ∧
          C.natCost costs (child g r) ≤ t.val-j.val := by
      rw [wireValue_step]
      by_cases fit : j.val ≤ t.val
      · simp [compiledGate,termGate,source,fit,GateOp.eval,earlier,remainder]
      · simp [compiledGate,termGate,source,fit,GateOp.eval]
    simp_rw [split]
    constructor
    · rintro ⟨j,fit,left,right⟩
      omega
    · intro sum
      let j : Fin (k+1) := ⟨C.natCost costs (child g l), by have bound := t.isLt; omega⟩
      refine ⟨j,?_,le_rfl,?_⟩
      · change C.natCost costs (child g l) ≤ t.val
        omega
      · change C.natCost costs (child g r) ≤ t.val - C.natCost costs (child g l)
        omega
termination_by g.val
decreasing_by exact child_lt _ _

private theorem monotone_decides_weighted_threshold (C : Circuit V s) (σ : V → Bool ⊕ Fin n)
    (k : ℕ) (weights : InputWeights V) (ordered : ∀ v, weights.lo v ≤ weights.hi v) :
    MonotoneDecides (2*s*(k+1)^2) (fun X =>
      C.eval (fun v => (weights.cost σ X v : ℝ)) C.output ≤ (k:ℝ)) := by
  have mono := thresholdTest_mono C σ weights k
  have fan : FanInTwo (buildThresholdTest C σ weights k) := by
    intro g member
    obtain ⟨basis,arity⟩ := mono g member
    have allowed : g.op = .and ∨ g.op = .or := by simpa using basis
    exact ⟨by rcases allowed with h | h <;> simp [h],arity⟩
  refine ⟨buildThresholdTest C σ weights k,
    ⟨fan,thresholdTest_readsBack C σ weights k,?_,(buildThresholdTest_size C σ weights k).le⟩,mono,?_⟩
  · change thresholdSignal n C.output (Fin.last k) < n+2+(buildThresholdTest C σ weights k).gates.length
    rw [thresholdTest_length]
    exact Nat.add_lt_add_left (slot C.output (Fin.last k) (Fin.last k) 1).isLt _
  · intro X
    change wireValue C σ weights k X (thresholdSignal n C.output (Fin.last k)) = true ↔
      C.eval (fun v => (weights.cost σ X v : ℝ)) C.output ≤ (k:ℝ)
    rw [threshold_eval_nat C σ weights ordered, C.eval_eq_natCost]
    exact Nat.cast_le.symm

/-- Compare a min-plus value to an integer threshold by sharing Boolean thresholds
at every gate. An allowed input uses its lower cost. All constants are scaled. -/
theorem monotone_decides_scaled_threshold (C : Circuit V s) (σ : V → Bool ⊕ Fin n)
    (k : ℕ) (lo hi : V → ℕ) (scale : ℕ) (ordered : ∀ v, lo v ≤ hi v) :
    MonotoneDecides (2*s*(k+1)^2) (fun X =>
      C.evalScaled scale (fun v => if (σ v).elim id X then (lo v:ℝ) else (hi v:ℝ)) C.output ≤ (k:ℝ)) := by
  let weights : InputWeights V := ⟨lo,hi⟩
  have costs (X : Fin n → Bool) : (fun v => (weights.cost σ X v : ℝ)) =
      (fun v => if (σ v).elim id X then (lo v:ℝ) else (hi v:ℝ)) := by
    funext v
    cases bit : (σ v).elim id X <;> simp [InputWeights.cost, weights, bit]
  simpa only [costs, Circuit.evalScaled, Circuit.scaleConstants_output] using
    monotone_decides_weighted_threshold (C.scaleConstants scale) σ k weights ordered

/-- The zero/one specialization of the monotone threshold compiler. -/
theorem monotone_decides_threshold (C : Circuit V s) (σ : V → Bool ⊕ Fin n) (k : ℕ) :
    MonotoneDecides (2*s*(k+1)^2) (fun X =>
      C.eval (zeroCosts (fun v => (σ v).elim id X)) C.output ≤ (k:ℝ)) := by
  have costs (X : Fin n → Bool) : (fun v => if (σ v).elim id X then (0:ℝ) else 1) =
      zeroCosts (fun v => (σ v).elim id X) := rfl
  simpa only [Circuit.evalScaled_one, Nat.cast_zero, Nat.cast_one, costs] using
    monotone_decides_scaled_threshold C σ k (fun _ => 0) (fun _ => 1) 1 (fun _ => Nat.zero_le _)

/-- A strict separation of two promises at an integral cost threshold transfers
to a fan-in-two monotone Boolean circuit with the same threshold bound. -/
theorem monotone_separates_threshold (C : Circuit V s) (σ : V → Bool ⊕ Fin n) (k : ℕ)
    (yes no : (Fin n → Bool) → Prop)
    (low : ∀ X, yes X → C.eval (zeroCosts (fun v => (σ v).elim id X)) C.output ≤ (k:ℝ))
    (high : ∀ X, no X → (k:ℝ) < C.eval (zeroCosts (fun v => (σ v).elim id X)) C.output) :
    ∃ D : BoolCircuit, Admissible n (2*s*(k+1)^2) D ∧ Monotone2 D ∧
      (∀ X, yes X → D.eval (input X) = true) ∧ (∀ X, no X → D.eval (input X) = false) := by
  obtain ⟨D,valid,mono,computed⟩ := monotone_decides_threshold C σ k
  exact ⟨D,valid,mono,fun X h => (computed X).mpr (low X h),
    fun X h => Bool.eq_false_of_not_eq_true fun hit => (not_le_of_gt (high X h)) ((computed X).mp hit)⟩

end PEqualNP.ResolutionCover.MinPlus
