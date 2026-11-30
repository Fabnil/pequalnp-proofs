import BooleanCliqueProbe

/-!
# Boolean circuits on positive binary weights

A raw input uses a fixed Boolean constant or a bit encoded by a weight of one or two.
The output is exactly zero or one on that cube. The embedding uses one sparse gate
per native gate and keeps the native semantics of missing reads and missing outputs.
-/

namespace PEqualNP.ResolutionCover.ExplicitReal.BooleanLift

open PEqualNP.CircuitLowerBounds (GateOp)
open PEqualNP.MetaComplexity (FanInTwo HasCircuitSize)
open PEqualNP.ResolutionCover.RationalSimulation (DescriptionBound)
open MonotoneReal (bitValue)
open scoped BigOperators

local notation "BoolGate" => PEqualNP.CircuitLowerBounds.Gate
local notation "BoolCircuit" => PEqualNP.CircuitLowerBounds.Circuit

variable {V : Type} {n : ℕ}

def tappedBits (taps : Fin n → Bool ⊕ V) (x : V → Bool) : Fin n → Bool :=
  fun i => (taps i).elim id x

noncomputable def positiveWeights (x : V → Bool) : V → ℝ := fun v => 1 + bitValue (x v)

noncomputable def decodeWeights (w : V → ℝ) : V → Bool := by
  classical
  exact fun v => decide (w v = 2)

theorem positiveWeights_decode (w : V → ℝ) (legal : ∀ v, w v = 1 ∨ w v = 2) :
    positiveWeights (decodeWeights w) = w := by
  funext v
  rcases legal v with h | h <;> norm_num [positiveWeights, decodeWeights, bitValue, h]

private def sourceGate {j : ℕ} : Bool ⊕ V → Gate V j
  | .inl b => .affine (if b then 2 else 1) []
  | .inr v => .input v

private def shiftGate (i : Fin n) : Gate V (n + i.val) :=
  .affine (-1) [(i.castAdd i.val, unitWeight)]

private abbrev sourceLoc (m : ℕ) (i : Fin n) : Fin (n+n+1+m) :=
  ((i.castAdd n).castAdd 1).castAdd m

private abbrev bitLoc (m : ℕ) (i : Fin n) : Fin (n+n+1+m) :=
  ((Fin.natAdd n i).castAdd 1).castAdd m

private abbrev zeroLoc (n m : ℕ) : Fin (n+n+1+m) :=
  (Fin.natAdd (n+n) (0 : Fin 1)).castAdd m

private abbrev gateLoc (n : ℕ) {m : ℕ} (i : Fin m) : Fin (n+n+1+m) :=
  Fin.natAdd (n+n+1) i

private def resolve (n i k : ℕ) : Fin (n+n+1+i) :=
  if input : k < n then bitLoc i ⟨k, input⟩
  else if earlier : k - n < i then gateLoc n ⟨k - n, earlier⟩
  else zeroLoc n i

private def emit {j : ℕ} (g : BoolGate) (addr : ℕ → Fin j) : Gate V j :=
  match g.op, g.inputs with
  | .and, [] | .not, [] => .affine 1 []
  | .and, [i] | .or, [i] => .affine 0 [(addr i, unitWeight)]
  | .and, i :: k :: _ => .minimum (addr i) (addr k)
  | .or, i :: k :: _ => .maximum (addr i) (addr k)
  | .not, i :: _ => .neg (addr i)
  | _, _ => .affine 0 []

/-- The real address of a raw input, a gate output, or the shared missing-wire zero. -/
def liftTap (n : ℕ) (C : BoolCircuit) (k : ℕ) : Fin (n+n+1+C.size) :=
  resolve n C.size k

def liftCircuit (C : BoolCircuit) (taps : Fin n → Bool ⊕ V) :
    Circuit V (n+n+1+C.size) where
  gates := Fin.addCases (motive := fun g => Gate V g.val)
    (Fin.addCases (motive := fun g : Fin (n+n+1) => Gate V g.val)
      (Fin.addCases (motive := fun g : Fin (n+n) => Gate V g.val)
        (fun i => sourceGate (taps i)) shiftGate)
      (fun _ => .affine 0 []))
    (fun i => emit (C.gates.get i) (resolve n i.val))
  output := liftTap n C C.output

private theorem gate_source (C : BoolCircuit) (taps : Fin n → Bool ⊕ V) (i : Fin n) :
    (liftCircuit C taps).gates (sourceLoc C.size i) = sourceGate (taps i) := by
  simp only [liftCircuit, sourceLoc, Fin.addCases_left]

private theorem gate_bit (C : BoolCircuit) (taps : Fin n → Bool ⊕ V) (i : Fin n) :
    (liftCircuit C taps).gates (bitLoc C.size i) = shiftGate i := by
  simp only [liftCircuit, bitLoc, Fin.addCases_left, Fin.addCases_right]

private theorem gate_zero (C : BoolCircuit) (taps : Fin n → Bool ⊕ V) :
    (liftCircuit C taps).gates (zeroLoc n C.size) = .affine 0 [] := by
  simp only [liftCircuit, zeroLoc, Fin.addCases_left, Fin.addCases_right]

private theorem gate_code (C : BoolCircuit) (taps : Fin n → Bool ⊕ V) (i : Fin C.size) :
    (liftCircuit C taps).gates (gateLoc n i) = emit (C.gates.get i) (resolve n i.val) := by
  simp only [liftCircuit, gateLoc, Fin.addCases_right]

private theorem eval_source (C : BoolCircuit) (taps : Fin n → Bool ⊕ V) (x : V → Bool)
    (i : Fin n) :
    eval (liftCircuit C taps) (positiveWeights x) (sourceLoc C.size i) =
      1 + bitValue (tappedBits taps x i) := by
  rw [eval, gate_source]
  cases h : taps i with
  | inl b => cases b <;> norm_num [sourceGate, tappedBits, h, bitValue]
  | inr v => simp [sourceGate, tappedBits, positiveWeights, h]

private theorem eval_bit (C : BoolCircuit) (taps : Fin n → Bool ⊕ V) (x : V → Bool)
    (i : Fin n) :
    eval (liftCircuit C taps) (positiveWeights x) (bitLoc C.size i) =
      bitValue (tappedBits taps x i) := by
  rw [eval, gate_bit]
  change ((-1 : ℚ) : ℝ) + ((unitWeight.val : ℝ) *
    eval (liftCircuit C taps) (positiveWeights x) (sourceLoc C.size i) + 0) = _
  rw [eval_source]
  norm_num [unitWeight]

private theorem eval_zero (C : BoolCircuit) (taps : Fin n → Bool ⊕ V) (w : V → ℝ) :
    eval (liftCircuit C taps) w (zeroLoc n C.size) = 0 := by
  rw [eval, gate_zero]
  simp

private noncomputable def valuesAt (C : BoolCircuit) (taps : Fin n → Bool ⊕ V)
    (w : V → ℝ) (i : ℕ) (hi : i ≤ C.size) : List ℝ :=
  List.ofFn (fun a : Fin n => eval (liftCircuit C taps) w (bitLoc C.size a)) ++
    List.ofFn (fun a : Fin i => eval (liftCircuit C taps) w (gateLoc n (Fin.castLE hi a)))

private theorem read_ofFn {α : Type} {m : ℕ} (f : Fin m → α) (d : α) (i : Fin m) :
    (List.ofFn f).getD i.val d = f i := by
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp

private theorem eval_resolve (C : BoolCircuit) (taps : Fin n → Bool ⊕ V)
    (w : V → ℝ) (i : ℕ) (hi : i ≤ C.size) (k : ℕ) :
    eval (liftCircuit C taps) w
        (Fin.castLE (Nat.add_le_add_left hi (n+n+1)) (resolve n i k)) =
      (valuesAt C taps w i hi).getD k 0 := by
  let inputs := List.ofFn (fun a : Fin n => eval (liftCircuit C taps) w (bitLoc C.size a))
  have length : inputs.length = n := by simp [inputs]
  by_cases input : k < n
  · rw [resolve, dite_eq_left input]
    change eval (liftCircuit C taps) w (bitLoc C.size ⟨k, input⟩) = _
    rw [valuesAt, List.getD_append inputs _ 0 k (by omega)]
    exact (read_ofFn (fun a : Fin n => eval (liftCircuit C taps) w (bitLoc C.size a))
      0 ⟨k, input⟩).symm
  · by_cases earlier : k - n < i
    · let j : Fin i := ⟨k-n, earlier⟩
      rw [resolve, dite_eq_right input, dite_eq_left earlier]
      change eval (liftCircuit C taps) w (gateLoc n (Fin.castLE hi j)) = _
      rw [valuesAt, List.getD_append_right inputs _ 0 k (by omega), length]
      exact (read_ofFn (fun a : Fin i => eval (liftCircuit C taps) w (gateLoc n (Fin.castLE hi a)))
        0 j).symm
    · rw [resolve, dite_eq_right input, dite_eq_right earlier]
      change eval (liftCircuit C taps) w (zeroLoc n C.size) = _
      rw [eval_zero]
      symm
      apply List.getD_eq_default
      simp only [valuesAt, List.length_append, List.length_ofFn]
      omega

private def boolGateValue (g : BoolGate) (xs : List Bool) : Bool :=
  g.op.eval (g.inputs.map fun k => xs.getD k false)

private theorem eval_emit {s : ℕ} (E : Circuit V s) (w : V → ℝ) (atGate : Fin s)
    (raw : BoolGate) (addr : ℕ → Fin atGate.val) (xs : List Bool)
    (shape : raw.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (arity : raw.inputs.length ≤ 2)
    (code : E.gates atGate = emit raw addr)
    (reads : ∀ k, eval E w (child atGate (addr k)) = bitValue (xs.getD k false)) :
    eval E w atGate = bitValue (boolGateValue raw xs) := by
  rw [eval, code]
  rcases raw with ⟨op, wires⟩
  change op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) at shape
  change wires.length ≤ 2 at arity
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at shape
  rcases shape with rfl | rfl | rfl
  · cases wires with
    | nil => norm_num [emit, boolGateValue, GateOp.eval, bitValue]
    | cons a rest =>
      cases rest with
      | nil =>
          norm_num [emit, boolGateValue, GateOp.eval, reads, unitWeight]
      | cons b rest =>
        cases rest with
        | nil =>
            simp only [emit, boolGateValue, GateOp.eval, List.map_cons, List.map_nil, reads]
            cases xs.getD a false <;> cases xs.getD b false <;> norm_num [bitValue, min_def, List.all]
        | cons c tail => simp at arity
  · cases wires with
    | nil => norm_num [emit, boolGateValue, GateOp.eval, bitValue]
    | cons a rest =>
      cases rest with
      | nil =>
          norm_num [emit, boolGateValue, GateOp.eval, reads, unitWeight]
      | cons b rest =>
        cases rest with
        | nil =>
            simp only [emit, boolGateValue, GateOp.eval, List.map_cons, List.map_nil, reads]
            cases xs.getD a false <;> cases xs.getD b false <;> norm_num [bitValue, max_def, List.any]
        | cons c tail => simp at arity
  · cases wires with
    | nil => norm_num [emit, boolGateValue, GateOp.eval, bitValue]
    | cons a rest =>
        simp only [emit, boolGateValue, GateOp.eval, List.map_cons, reads]
        cases xs.getD a false <;> norm_num [bitValue]

private def boolRun (gs : List BoolGate) (input : List Bool) : List Bool :=
  gs.foldl (fun xs g => xs ++ [boolGateValue g xs]) input

private theorem boolRun_snoc (gs : List BoolGate) (g : BoolGate) (input : List Bool) :
    boolRun (gs ++ [g]) input = boolRun gs input ++ [boolGateValue g (boolRun gs input)] := by
  simp [boolRun, List.foldl_append]

private theorem read_bit_lift (xs : List Bool) (k : ℕ) :
    (xs.map bitValue).getD k 0 = bitValue (xs.getD k false) := by
  change (xs.map bitValue).getD k (bitValue false) = _
  exact List.getD_map (l := xs) (d := false) (n := k) bitValue

private theorem boolRun_take_eq (C : BoolCircuit) (legal : FanInTwo C)
    (taps : Fin n → Bool ⊕ V) (x : V → Bool) (i : ℕ) (hi : i ≤ C.size) :
    (boolRun (C.gates.take i) (List.ofFn (tappedBits taps x))).map bitValue =
      valuesAt C taps (positiveWeights x) i hi := by
  induction i with
  | zero =>
      simp [boolRun, valuesAt, List.map_ofFn, Function.comp_def, eval_bit]
  | succ i ih =>
      have before : i < C.gates.length := hi
      let j : Fin C.size := ⟨i, before⟩
      let soFar := boolRun (C.gates.take i) (List.ofFn (tappedBits taps x))
      have prior : soFar.map bitValue = valuesAt C taps (positiveWeights x) i before.le :=
        ih before.le
      have reads (k : ℕ) : eval (liftCircuit C taps) (positiveWeights x)
          (child (gateLoc n j) (resolve n i k)) = bitValue (soFar.getD k false) := by
        change eval (liftCircuit C taps) (positiveWeights x)
            (Fin.castLE (Nat.add_le_add_left before.le (n+n+1)) (resolve n i k)) = _
        rw [eval_resolve C taps (positiveWeights x) i before.le k, ← prior, read_bit_lift]
      have shape := legal (C.gates.get j) (List.get_mem _ _)
      have lastGate := eval_emit (liftCircuit C taps) (positiveWeights x) (gateLoc n j)
        (C.gates.get j) (resolve n i) soFar shape.1 shape.2 (gate_code C taps j) reads
      rw [List.take_succ_eq_append_getElem before]
      change (boolRun (C.gates.take i ++ [C.gates.get j])
        (List.ofFn (tappedBits taps x))).map bitValue = _
      rw [boolRun_snoc]
      change (soFar ++ [boolGateValue (C.gates.get j) soFar]).map bitValue = _
      rw [List.map_append, List.map_singleton, prior, ← lastGate]
      unfold valuesAt
      rw [List.ofFn_succ_last, List.append_assoc]
      rfl

/-- Every raw input and every gate output can be read through the lifted circuit.
An invalid raw address returns zero. -/
theorem eval_liftTap (C : BoolCircuit) (legal : FanInTwo C) (taps : Fin n → Bool ⊕ V)
    (x : V → Bool) (k : ℕ) :
    eval (liftCircuit C taps) (positiveWeights x) (liftTap n C k) =
      bitValue ((C.wires (List.ofFn (tappedBits taps x))).getD k false) := by
  have values := eval_resolve C taps (positiveWeights x) C.size le_rfl k
  rw [← boolRun_take_eq C legal taps x C.size le_rfl] at values
  rw [show C.gates.take C.size = C.gates from List.take_length, read_bit_lift] at values
  exact values

theorem eval_liftCircuit (C : BoolCircuit) (legal : FanInTwo C) (taps : Fin n → Bool ⊕ V)
    (x : V → Bool) :
    eval (liftCircuit C taps) (positiveWeights x) (liftCircuit C taps).output =
      bitValue (C.eval (List.ofFn (tappedBits taps x))) :=
  eval_liftTap C legal taps x C.output

theorem eval_liftTap_on_weights (C : BoolCircuit) (legal : FanInTwo C)
    (taps : Fin n → Bool ⊕ V) (w : V → ℝ) (binary : ∀ v, w v = 1 ∨ w v = 2) (k : ℕ) :
    eval (liftCircuit C taps) w (liftTap n C k) =
      bitValue ((C.wires (List.ofFn (tappedBits taps (decodeWeights w)))).getD k false) := by
  conv_lhs => rw [← positiveWeights_decode w binary]
  exact eval_liftTap C legal taps (decodeWeights w) k

theorem eval_liftCircuit_on_weights (C : BoolCircuit) (legal : FanInTwo C)
    (taps : Fin n → Bool ⊕ V) (w : V → ℝ) (binary : ∀ v, w v = 1 ∨ w v = 2) :
    eval (liftCircuit C taps) w (liftCircuit C taps).output =
      bitValue (C.eval (List.ofFn (tappedBits taps (decodeWeights w)))) :=
  eval_liftTap_on_weights C legal taps w binary C.output

private def SmallGate {j : ℕ} (g : Gate V j) : Prop :=
  g.readCount ≤ 2 ∧ g.parameters.length ≤ 2 ∧
    ∀ a ∈ g.parameters, a.den = 1 ∧ a.num.natAbs ≤ 2

private theorem small_source {j : ℕ} (tap : Bool ⊕ V) : SmallGate (sourceGate (j := j) tap) := by
  cases tap with
  | inl b =>
      cases b <;> simp [SmallGate, sourceGate, Gate.readCount, Gate.parameters]
  | inr v => simp [SmallGate, sourceGate, Gate.readCount, Gate.parameters]

private theorem small_shift (i : Fin n) : SmallGate (shiftGate (V := V) i) := by
  simp [SmallGate, shiftGate, Gate.readCount, Gate.parameters, unitWeight]

private theorem small_emit {j : ℕ} (g : BoolGate) (addr : ℕ → Fin j) :
    SmallGate (emit (V := V) g addr) := by
  rcases g with ⟨op, wires⟩
  cases wires with
  | nil =>
      cases op <;> simp [SmallGate, emit, Gate.readCount, Gate.parameters]
  | cons a rest =>
      cases rest <;> cases op <;>
        simp [SmallGate, emit, Gate.readCount, Gate.parameters, unitWeight]

private theorem lift_small_gate (C : BoolCircuit) (taps : Fin n → Bool ⊕ V)
    (g : Fin (n+n+1+C.size)) : SmallGate ((liftCircuit C taps).gates g) := by
  refine Fin.addCases (motive := fun j => SmallGate ((liftCircuit C taps).gates j)) ?_ ?_ g
  · intro p
    refine Fin.addCases (motive := fun j : Fin (n+n+1) =>
      SmallGate ((liftCircuit C taps).gates (j.castAdd C.size))) ?_ ?_ p
    · intro j
      refine Fin.addCases (motive := fun k : Fin (n+n) =>
        SmallGate ((liftCircuit C taps).gates ((k.castAdd 1).castAdd C.size))) ?_ ?_ j
      · intro i
        change SmallGate ((liftCircuit C taps).gates (sourceLoc C.size i))
        rw [gate_source]
        exact small_source (taps i)
      · intro i
        change SmallGate ((liftCircuit C taps).gates (bitLoc C.size i))
        rw [gate_bit]
        exact small_shift i
    · intro i
      have h : i = 0 := Subsingleton.elim _ _
      subst i
      change SmallGate ((liftCircuit C taps).gates (zeroLoc n C.size))
      rw [gate_zero]
      simp [SmallGate, Gate.readCount, Gate.parameters]
  · intro i
    change SmallGate ((liftCircuit C taps).gates (gateLoc n i))
    rw [gate_code]
    exact small_emit _ _

theorem liftCircuit_small_parameters (C : BoolCircuit) (taps : Fin n → Bool ⊕ V)
    (a : ℚ) (listed : a ∈ (liftCircuit C taps).parameters) :
    a.den = 1 ∧ a.num.natAbs ≤ 2 := by
  obtain ⟨ps, hps, ha⟩ := List.mem_flatten.mp listed
  obtain ⟨g, rfl⟩ := List.mem_ofFn.mp hps
  exact (lift_small_gate C taps g).2.2 a ha

/-- Every listed coefficient is an integer. -/
theorem liftCircuit_commonDenom (C : BoolCircuit) (taps : Fin n → Bool ⊕ V) :
    (liftCircuit C taps).commonDenom = 1 := by
  unfold Circuit.commonDenom
  have same : (liftCircuit C taps).parameters.map Rat.den =
      (liftCircuit C taps).parameters.map (fun _ => 1) := by
    exact List.map_congr_left (fun a ha => (liftCircuit_small_parameters C taps a ha).1)
  rw [same, List.map_const', List.prod_replicate]
  simp

private theorem sum_le_twice {s : ℕ} (f : Fin s → ℕ) (small : ∀ i, f i ≤ 2) :
    (∑ i, f i) ≤ 2*s := by
  calc
    (∑ i, f i) ≤ ∑ _ : Fin s, (2 : ℕ) := Finset.sum_le_sum (fun i _ => small i)
    _ = _ := by simp [Nat.mul_comm]

theorem liftCircuit_descriptionBound (C : BoolCircuit) (taps : Fin n → Bool ⊕ V) :
    DescriptionBound (liftCircuit C taps) (2 * (n+n+1+C.size)) := by
  refine ⟨by omega, ?_, ?_, ?_⟩
  · exact sum_le_twice _ (fun i => (lift_small_gate C taps i).1)
  · let E := liftCircuit C taps
    have same : E.parameters.map (fun a => a.den.log2+1) = E.parameters.map (fun _ => 1) := by
      apply List.map_congr_left
      intro a ha
      rw [(liftCircuit_small_parameters C taps a ha).1]
      decide
    change (E.parameters.map (fun a => a.den.log2+1)).sum ≤ _
    rw [same, List.map_const', List.sum_replicate_nat, Nat.mul_one]
    unfold Circuit.parameters
    rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]
    exact sum_le_twice _ (fun i => (lift_small_gate C taps i).2.1)
  · intro a ha
    apply (liftCircuit_small_parameters C taps a ha).2.trans
    have ge : 1 ≤ 2*(n+n+1+C.size) := by omega
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) ge

private theorem description_weaken {s S T : ℕ} {E : Circuit V s}
    (h : DescriptionBound E S) (le : S ≤ T) : DescriptionBound E T :=
  ⟨h.gates.trans le, h.references.trans le, h.denominatorBits.trans le,
    fun a ha => (h.numeratorAbs a ha).trans (Nat.pow_le_pow_right (by decide) le)⟩

/-- Lift a small Boolean circuit with arbitrary constant or weight-bit input taps. -/
theorem exists_rational_lift_of_hasCircuitSize {g : ℕ} {f : (Fin n → Bool) → Bool}
    (taps : Fin n → Bool ⊕ V) (small : HasCircuitSize n f g) :
    ∃ (s : ℕ) (E : Circuit V s),
      DescriptionBound E (2 * (n+n+1+g)) ∧
      ∀ w : V → ℝ, (∀ v, w v = 1 ∨ w v = 2) →
        eval E w E.output = bitValue (f (tappedBits taps (decodeWeights w))) := by
  obtain ⟨C, legal, count, correct⟩ := small
  refine ⟨n+n+1+C.size, liftCircuit C taps,
    description_weaken (liftCircuit_descriptionBound C taps) (by omega), ?_⟩
  intro w binary
  rw [eval_liftCircuit_on_weights C legal taps w binary, correct]

end PEqualNP.ResolutionCover.ExplicitReal.BooleanLift
