import MinPlusCircuit
import DualRailSemantics

namespace PEqualNP.ResolutionCover.MinPlus

open ExplicitReal.DualRail (Instr run compileLiteral)
open MonotoneReal (bitValue)
open PEqualNP.MetaComplexity (Monotone2)

variable {V : Type} {s : ℕ}

/-- Extend the gate array without changing the earlier wire indices. -/
def Circuit.appendGate (P : Circuit V s) (gate : Gate V s) : Circuit V (s+1) where
  gates := Fin.addCases (motive := fun i => Gate V i.val) P.gates
    (fun i => Fin.cases (motive := fun j : Fin 1 => Gate V (s+j.val)) gate
      (fun j => Fin.elim0 j) i)
  output := Fin.last s

@[simp] theorem Circuit.appendGate_previous (P : Circuit V s) (gate : Gate V s) (i : Fin s) :
    (P.appendGate gate).gates i.castSucc = P.gates i := by
  change (P.appendGate gate).gates (i.castAdd 1) = _
  simp only [Circuit.appendGate, Fin.addCases_left]

@[simp] theorem Circuit.appendGate_last (P : Circuit V s) (gate : Gate V s) :
    (P.appendGate gate).gates (Fin.last s) = gate := by
  change (P.appendGate gate).gates (Fin.natAdd s (0 : Fin 1)) = _
  simp [Circuit.appendGate]

@[simp] theorem Circuit.eval_appendGate_previous (P : Circuit V s) (gate : Gate V s)
    (w : V → ℝ) (i : Fin s) :
    (P.appendGate gate).eval w i.castSucc = P.eval w i := by
  have prev (a : Fin i.val) :
      (P.appendGate gate).eval w (child i.castSucc a) = P.eval w (child i a) :=
    P.eval_appendGate_previous gate w (child i a)
  conv_lhs => rw [Circuit.eval, Circuit.appendGate_previous]
  conv_rhs => rw [Circuit.eval]
  cases P.gates i <;> simp only [prev]
termination_by i.val
decreasing_by exact child_lt _ _

@[simp] theorem Circuit.eval_appendGate_last (P : Circuit V s) (gate : Gate V s) (w : V → ℝ) :
    (P.appendGate gate).eval w (Fin.last s) =
      match gate with
      | .input v => w v
      | .constant b => (b : ℝ)
      | .minimum a b => min (P.eval w a) (P.eval w b)
      | .add a b => P.eval w a + P.eval w b := by
  have prev (a : Fin s) : (P.appendGate gate).eval w (child (Fin.last s) a) = P.eval w a :=
    P.eval_appendGate_previous gate w a
  rw [Circuit.eval, Circuit.appendGate_last]
  cases gate <;> simp only [prev]

theorem Circuit.boundedConstants_appendGate (P : Circuit V s) (gate : Gate V s) {m : ℕ}
    (bounded : P.BoundedConstants m) (last : ∀ c, gate = .constant c → c ≤ m) :
    (P.appendGate gate).BoundedConstants m := by
  intro i c
  refine Fin.lastCases (motive := fun j => (P.appendGate gate).gates j = .constant c → c ≤ m)
    ?_ ?_ i
  · simpa only [Circuit.appendGate_last] using last c
  · intro j
    simpa only [Circuit.appendGate_previous] using bounded j c

/-- A shared min-plus circuit with a list of designated Boolean wires. -/
structure BitWires (V : Type) (s : ℕ) where
  circuit : Circuit V s
  zero : Fin s
  one : Fin s
  wires : List (Fin s)

noncomputable def BitWires.values (P : BitWires V s) (w : V → ℝ) : List ℝ :=
  P.wires.map (P.circuit.eval w)

theorem BitWires.eval_read (P : BitWires V s) (w : V → ℝ)
    (zero : P.circuit.eval w P.zero = 0) (i : ℕ) :
    P.circuit.eval w (P.wires.getD i P.zero) = (P.values w).getD i 0 := by
  rw [BitWires.values, ← zero, List.getD_map]

private def extraGate (P : BitWires V s) : Instr → Gate V s
  | .maximum a b => .add (P.wires.getD a P.zero) (P.wires.getD b P.zero)
  | _ => .constant 0

private def instructionGate (P : BitWires V s) : Instr → Gate V (s+1)
  | .constant b => .constant (if b then 1 else 0)
  | .copy i => .minimum (P.wires.getD i P.zero).castSucc (P.wires.getD i P.zero).castSucc
  | .minimum a b => .minimum (P.wires.getD a P.zero).castSucc (P.wires.getD b P.zero).castSucc
  | .maximum _ _ => .minimum P.one.castSucc (Fin.last s)

private def appendInstruction (P : BitWires V s) (i : Instr) : BitWires V (s+2) where
  circuit := (P.circuit.appendGate (extraGate P i)).appendGate (instructionGate P i)
  zero := P.zero.castSucc.castSucc
  one := P.one.castSucc.castSucc
  wires := P.wires.map (fun j => j.castSucc.castSucc) ++ [Fin.last (s+1)]

private theorem appendInstruction_bounded (P : BitWires V s) (i : Instr)
    (bounded : P.circuit.BoundedConstants 1) :
    (appendInstruction P i).circuit.BoundedConstants 1 := by
  apply Circuit.boundedConstants_appendGate
  · apply Circuit.boundedConstants_appendGate _ _ bounded
    cases i <;> simp [extraGate]
  · cases i with
    | constant b => cases b <;> simp [instructionGate]
    | copy _ | minimum _ _ | maximum _ _ => simp [instructionGate]

private theorem read_bit (xs : List ℝ) (bits : ∀ x ∈ xs, x = 0 ∨ x = 1) (i : ℕ) :
    xs.getD i 0 = 0 ∨ xs.getD i 0 = 1 := by
  by_cases here : i < xs.length
  · rw [List.getD_eq_getElem _ _ here]
    exact bits _ (List.getElem_mem here)
  · rw [List.getD_eq_default _ _ (by omega)]
    exact Or.inl rfl

private theorem eval_instr_binary (xs : List ℝ) (bits : ∀ x ∈ xs, x = 0 ∨ x = 1)
    (i : Instr) : i.eval xs = 0 ∨ i.eval xs = 1 := by
  cases i with
  | constant b => cases b <;> simp [Instr.eval, bitValue]
  | copy a => exact read_bit xs bits a
  | minimum a b | maximum a b =>
    rcases read_bit xs bits a with ha | ha <;> rcases read_bit xs bits b with hb | hb <;>
      simp only [Instr.eval, ha, hb] <;> norm_num

private theorem appendInstruction_values (P : BitWires V s) (i : Instr) (w : V → ℝ)
    (h0 : P.circuit.eval w P.zero = 0) (h1 : P.circuit.eval w P.one = 1)
    (bits : ∀ x ∈ P.values w, x = 0 ∨ x = 1) :
    (appendInstruction P i).values w = P.values w ++ [i.eval (P.values w)] := by
  simp only [BitWires.values, appendInstruction, List.map_append, List.map_map, List.map_cons,
    List.map_nil, Function.comp_def, Circuit.eval_appendGate_previous, Circuit.eval_appendGate_last]
  change P.values w ++ [_] = P.values w ++ [i.eval (P.values w)]
  congr 2
  cases i with
  | constant b => cases b <;> simp [instructionGate, Instr.eval, bitValue]
  | copy a =>
    simp only [instructionGate, Instr.eval, Circuit.eval_appendGate_previous, min_self, P.eval_read w h0]
  | minimum a b =>
    simp only [instructionGate, Instr.eval, Circuit.eval_appendGate_previous, P.eval_read w h0]
  | maximum a b =>
    simp only [instructionGate, extraGate, Circuit.eval_appendGate_previous,
      Circuit.eval_appendGate_last, h1, Instr.eval, P.eval_read w h0]
    rcases read_bit (P.values w) bits a with ha | ha <;>
      rcases read_bit (P.values w) bits b with hb | hb <;> simp only [ha,hb] <;> norm_num

private theorem exists_appendInstructions (P : BitWires V s) (code : List Instr)
    (bounded : P.circuit.BoundedConstants 1) :
    ∃ (t : ℕ) (Q : BitWires V t), t = s+2*code.length ∧ Q.circuit.BoundedConstants 1 ∧
      (∀ w, Q.circuit.eval w Q.zero = P.circuit.eval w P.zero ∧
        Q.circuit.eval w Q.one = P.circuit.eval w P.one) ∧
      ∀ w, P.circuit.eval w P.zero = 0 → P.circuit.eval w P.one = 1 →
        (∀ x ∈ P.values w, x = 0 ∨ x = 1) → Q.values w = run code (P.values w) := by
  induction code generalizing s with
  | nil => exact ⟨s,P,by simp,bounded,fun _ => ⟨rfl,rfl⟩,fun _ _ _ _ => rfl⟩
  | cons op rest ih =>
    let R := appendInstruction P op
    have retained (w : V → ℝ) : R.circuit.eval w R.zero = P.circuit.eval w P.zero ∧
        R.circuit.eval w R.one = P.circuit.eval w P.one := by simp [R,appendInstruction]
    obtain ⟨t,Q,size,unit,consts,correct⟩ := ih R (appendInstruction_bounded P op bounded)
    refine ⟨t,Q,by simp only [List.length_cons]; omega,unit,
      fun w => ⟨(consts w).1.trans (retained w).1,(consts w).2.trans (retained w).2⟩,?_⟩
    intro w h0 h1 bits
    have output := appendInstruction_values P op w h0 h1 bits
    have binary : ∀ x ∈ R.values w, x = 0 ∨ x = 1 := by
      rw [show R.values w = _ from output]
      intro x mem
      rcases List.mem_append.mp mem with old | new
      · exact bits x old
      · rw [List.mem_singleton.mp new]
        exact eval_instr_binary (P.values w) bits op
    rw [correct w ((retained w).1.trans h0) ((retained w).2.trans h1) binary]
    simp only [R,output,run,List.foldl_cons]

/-- Compile a monotone Boolean gate list and retain every output tap. The bound
uses two min-plus gates per source gate, with only constants zero and one. -/
theorem exists_min_plus_literal_wires (P : BitWires V s)
    (D : PEqualNP.CircuitLowerBounds.Circuit) (mono : Monotone2 D)
    (bounded : P.circuit.BoundedConstants 1) :
    ∃ (t : ℕ) (Q : BitWires V t), t = s+2*D.size ∧ Q.circuit.BoundedConstants 1 ∧
      (∀ w, Q.circuit.eval w Q.zero = P.circuit.eval w P.zero ∧
        Q.circuit.eval w Q.one = P.circuit.eval w P.one) ∧
      ∀ (w : V → ℝ) (xs : List Bool), P.circuit.eval w P.zero = 0 → P.circuit.eval w P.one = 1 →
        P.values w = xs.map bitValue → Q.values w = (D.wires xs).map bitValue := by
  obtain ⟨t,Q,size,unit,consts,sound⟩ := exists_appendInstructions P (compileLiteral D) bounded
  refine ⟨t,Q,by simpa using size,unit,consts,?_⟩
  intro w xs h0 h1 vals
  have binary : ∀ x ∈ P.values w, x = 0 ∨ x = 1 := by
    rw [vals]
    intro x mem
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp mem
    cases b <;> simp [bitValue]
  rw [sound w h0 h1 binary, vals, ExplicitReal.DualRail.run_compileLiteral D mono]

end PEqualNP.ResolutionCover.MinPlus
