import BooleanCliqueProbe

namespace PEqualNP.ResolutionCover.ExplicitReal

open RationalSimulation (DescriptionBound)
open scoped BigOperators

variable {V : Type} {s t : ℕ}

private def Gate.shift {j : ℕ} (n : ℕ) : Gate V j → Gate V (n+j)
  | .input i => .input i
  | .affine bias terms => .affine bias (terms.map fun a => (Fin.natAdd n a.1, a.2))
  | .clamp a => .clamp (Fin.natAdd n a)
  | .minimum a b => .minimum (Fin.natAdd n a) (Fin.natAdd n b)
  | .maximum a b => .maximum (Fin.natAdd n a) (Fin.natAdd n b)
  | .neg a => .neg (Fin.natAdd n a)

@[simp] private theorem Gate.shift_readCount {j : ℕ} (n : ℕ) (g : Gate V j) :
    (g.shift n).readCount = g.readCount := by
  cases g <;> simp [Gate.shift, Gate.readCount]

@[simp] private theorem Gate.shift_parameters {j : ℕ} (n : ℕ) (g : Gate V j) :
    (g.shift n).parameters = g.parameters := by
  cases g <;> simp [Gate.shift, Gate.parameters, List.map_map, Function.comp_def]

/-- Concatenate two programs on common input coordinates and add their outputs. -/
def Circuit.add (P : Circuit V s) (Q : Circuit V t) : Circuit V (s+t+1) where
  gates := Fin.addCases (motive := fun i => Gate V i.val)
    (Fin.addCases (motive := fun i => Gate V i.val) P.gates (fun j => (Q.gates j).shift s))
    (fun i => Fin.cases (motive := fun j : Fin 1 => Gate V (s+t+j.val))
      (.affine 0 [(P.output.castAdd t, unitWeight), (Fin.natAdd s Q.output, unitWeight)])
      (fun z => Fin.elim0 z) i)
  output := Fin.last (s+t)

private abbrev addLeft (t : ℕ) (i : Fin s) : Fin (s+t+1) := (i.castAdd t).castAdd 1
private abbrev addRight (s : ℕ) (i : Fin t) : Fin (s+t+1) := (Fin.natAdd s i).castAdd 1

private theorem add_gate_left (P : Circuit V s) (Q : Circuit V t) (i : Fin s) :
    (P.add Q).gates (addLeft t i) = P.gates i := by
  simp only [Circuit.add, Fin.addCases_left]

private theorem add_gate_right (P : Circuit V s) (Q : Circuit V t) (i : Fin t) :
    (P.add Q).gates (addRight s i) = (Q.gates i).shift s := by
  simp only [Circuit.add, Fin.addCases_left, Fin.addCases_right]

private theorem add_gate_final (P : Circuit V s) (Q : Circuit V t) :
    (P.add Q).gates (Fin.natAdd (s+t) (0 : Fin 1)) =
      .affine 0 [(P.output.castAdd t, unitWeight), (Fin.natAdd s Q.output, unitWeight)] := by
  simp [Circuit.add]

private theorem eval_add_left (P : Circuit V s) (Q : Circuit V t) (w : V → ℝ) (i : Fin s) :
    eval (P.add Q) w (addLeft t i) = eval P w i := by
  have prev (a : Fin i.val) :
      eval (P.add Q) w (child (addLeft t i) a) = eval P w (child i a) :=
    eval_add_left P Q w (child i a)
  conv_lhs => rw [eval, add_gate_left]
  conv_rhs => rw [eval]
  cases P.gates i
  all_goals simp only [prev]
  rfl
termination_by i.val
decreasing_by exact child_lt _ _

private theorem eval_add_right (P : Circuit V s) (Q : Circuit V t) (w : V → ℝ) (i : Fin t) :
    eval (P.add Q) w (addRight s i) = eval Q w i := by
  have prev (a : Fin i.val) :
      eval (P.add Q) w (child (addRight s i) (Fin.natAdd s a)) = eval Q w (child i a) :=
    eval_add_right P Q w (child i a)
  conv_lhs => rw [eval, add_gate_right]
  conv_rhs => rw [eval]
  cases Q.gates i <;> simp [Gate.shift, List.map_map, Function.comp_def, prev]
termination_by i.val
decreasing_by exact child_lt _ _

theorem Circuit.eval_add (P : Circuit V s) (Q : Circuit V t) (w : V → ℝ) :
    eval (P.add Q) w (P.add Q).output = eval P w P.output + eval Q w Q.output := by
  have output : (P.add Q).gates (P.add Q).output =
      .affine 0 [(P.output.castAdd t, unitWeight), (Fin.natAdd s Q.output, unitWeight)] := by
    exact add_gate_final P Q
  rw [eval, output]
  change ((0:ℚ):ℝ) + ((unitWeight.val:ℝ)*eval (P.add Q) w (addLeft t P.output) +
    ((unitWeight.val:ℝ)*eval (P.add Q) w (addRight s Q.output)+0)) = _
  simp [unitWeight, eval_add_left, eval_add_right]

private theorem add_readCount (P : Circuit V s) (Q : Circuit V t) :
    (P.add Q).readCount = P.readCount+Q.readCount+2 := by
  simp only [Circuit.readCount, Circuit.add, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right,
    Gate.shift_readCount]
  norm_num [Gate.readCount]; rfl

private theorem add_parameters (P : Circuit V s) (Q : Circuit V t) :
    (P.add Q).parameters = P.parameters ++ Q.parameters ++ [0,1,1] := by
  unfold Circuit.parameters
  rw [List.ofFn_add (n:=s+t) (m:=1), List.ofFn_add (n:=s) (m:=t)]
  simp only [List.flatten_append, List.ofFn_succ, List.ofFn_zero, List.flatten_cons,
    List.flatten_nil, List.append_nil]
  change ((List.ofFn fun i : Fin s => ((P.add Q).gates (addLeft t i)).parameters).flatten ++
      (List.ofFn fun i : Fin t => ((P.add Q).gates (addRight s i)).parameters).flatten) ++
      ((P.add Q).gates (Fin.natAdd (s+t) (0 : Fin 1))).parameters = _
  simp only [add_gate_left, add_gate_right, Gate.shift_parameters, add_gate_final]
  rfl

theorem DescriptionBound.add_circuits {P : Circuit V s} {Q : Circuit V t} {a b : ℕ}
    (left : DescriptionBound P a) (right : DescriptionBound Q b) :
    DescriptionBound (P.add Q) (a+b+3) := by
  constructor
  · have ha := left.gates
    have hb := right.gates
    omega
  · rw [add_readCount]
    have ha := left.references
    have hb := right.references
    omega
  · rw [add_parameters]
    have ha := left.denominatorBits
    have hb := right.denominatorBits
    simp at *
    omega
  · intro c member
    rw [add_parameters, List.mem_append, List.mem_append] at member
    rcases member with (first | second) | last
    · exact (left.numeratorAbs c first).trans (Nat.pow_le_pow_right (by decide) (by omega))
    · exact (right.numeratorAbs c second).trans (Nat.pow_le_pow_right (by decide) (by omega))
    · simp at last
      rcases last with rfl | rfl <;> simp [Nat.one_le_two_pow]

/-- Add a finite family of explicitly described real programs. -/
theorem exists_circuit_sum (n S : ℕ) (f : Fin n → (V → ℝ) → ℝ)
    (domain : (V → ℝ) → Prop)
    (parts : ∀ i, ∃ (s : ℕ) (C : Circuit V s), DescriptionBound C S ∧
      ∀ w, domain w → eval C w C.output = f i w) :
    ∃ (s : ℕ) (C : Circuit V s), DescriptionBound C (n*(S+3)+1) ∧
      ∀ w, domain w → eval C w C.output = ∑ i, f i w := by
  induction n with
  | zero =>
    let C : Circuit V 1 := ⟨fun _ => .affine 0 [], 0⟩
    refine ⟨1, C, ?_, ?_⟩
    · simp only [Nat.zero_mul, Nat.zero_add]
      constructor
      · rfl
      · simp [Circuit.readCount, C, Gate.readCount]
      · simp [Circuit.parameters, C, Gate.parameters]
      · intro c mem
        have eq : c=0 := by simpa [Circuit.parameters, C, Gate.parameters] using mem
        subst c
        decide
    · intro w _
      rw [eval]
      simp [C]
  | succ n ih =>
    obtain ⟨s, P, left, evalLeft⟩ := parts 0
    obtain ⟨t, Q, right, evalRight⟩ :=
      ih (fun i w => f i.succ w) (fun i => parts i.succ)
    refine ⟨s+t+1, P.add Q, ?_, ?_⟩
    · have cost : S+(n*(S+3)+1)+3 = (n+1)*(S+3)+1 := by
        rw [Nat.succ_mul]
        omega
      rw [← cost]
      exact DescriptionBound.add_circuits left right
    · intro w within
      rw [Circuit.eval_add, evalLeft w within, evalRight w within, Fin.sum_univ_succ]

end PEqualNP.ResolutionCover.ExplicitReal
