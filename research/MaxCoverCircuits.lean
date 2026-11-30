import OptimizerSum

namespace PEqualNP.ResolutionCover.ExplicitReal

open RationalSimulation (DescriptionBound)
open PerfectCover (Triple perfectCNF)
open BinaryWeights (ApproximatesOneTwo)
open Polytope (point weightedScore)
open PEqualNP.ProofComplexity (Satisfies)
open scoped BigOperators

variable {V : Type} {s t : ℕ}

private def Gate.offset {j : ℕ} (n : ℕ) : Gate V j → Gate V (n+j)
  | .input i => .input i
  | .affine bias terms => .affine bias (terms.map fun a => (Fin.natAdd n a.1, a.2))
  | .clamp a => .clamp (Fin.natAdd n a)
  | .minimum a b => .minimum (Fin.natAdd n a) (Fin.natAdd n b)
  | .maximum a b => .maximum (Fin.natAdd n a) (Fin.natAdd n b)
  | .neg a => .neg (Fin.natAdd n a)

@[simp] private theorem Gate.offset_readCount {j : ℕ} (n : ℕ) (g : Gate V j) :
    (g.offset n).readCount = g.readCount := by
  cases g <;> simp [Gate.offset, Gate.readCount]

@[simp] private theorem Gate.offset_parameters {j : ℕ} (n : ℕ) (g : Gate V j) :
    (g.offset n).parameters = g.parameters := by
  cases g <;> simp [Gate.offset, Gate.parameters, List.map_map, Function.comp_def]

private def maximumCircuit (P : Circuit V s) (Q : Circuit V t) : Circuit V (s+t+1) where
  gates := Fin.addCases (motive := fun i => Gate V i.val)
    (Fin.addCases (motive := fun i => Gate V i.val) P.gates (fun j => (Q.gates j).offset s))
    (fun i => Fin.cases (motive := fun j : Fin 1 => Gate V (s+t+j.val))
      (.maximum (P.output.castAdd t) (Fin.natAdd s Q.output)) (fun z => Fin.elim0 z) i)
  output := Fin.last (s+t)

private abbrev maxLeft (t : ℕ) (i : Fin s) : Fin (s+t+1) := (i.castAdd t).castAdd 1
private abbrev maxRight (s : ℕ) (i : Fin t) : Fin (s+t+1) := (Fin.natAdd s i).castAdd 1

private theorem maximum_gate_left (P : Circuit V s) (Q : Circuit V t) (i : Fin s) :
    (maximumCircuit P Q).gates (maxLeft t i) = P.gates i := by
  simp only [maximumCircuit, Fin.addCases_left]

private theorem maximum_gate_right (P : Circuit V s) (Q : Circuit V t) (i : Fin t) :
    (maximumCircuit P Q).gates (maxRight s i) = (Q.gates i).offset s := by
  simp only [maximumCircuit, Fin.addCases_left, Fin.addCases_right]

private theorem maximum_gate_output (P : Circuit V s) (Q : Circuit V t) :
    (maximumCircuit P Q).gates (Fin.natAdd (s+t) (0 : Fin 1)) =
      .maximum (P.output.castAdd t) (Fin.natAdd s Q.output) := by
  simp [maximumCircuit]

private theorem eval_max_left (P : Circuit V s) (Q : Circuit V t) (w : V → ℝ) (i : Fin s) :
    eval (maximumCircuit P Q) w (maxLeft t i) = eval P w i := by
  have prior (a : Fin i.val) : eval (maximumCircuit P Q) w (child (maxLeft t i) a) =
      eval P w (child i a) := eval_max_left P Q w (child i a)
  conv_lhs => rw [eval, maximum_gate_left]
  conv_rhs => rw [eval]
  cases P.gates i
  all_goals simp only [prior]
  rfl
termination_by i.val
decreasing_by exact child_lt _ _

private theorem eval_max_right (P : Circuit V s) (Q : Circuit V t) (w : V → ℝ) (i : Fin t) :
    eval (maximumCircuit P Q) w (maxRight s i) = eval Q w i := by
  have prior (a : Fin i.val) :
      eval (maximumCircuit P Q) w (child (maxRight s i) (Fin.natAdd s a)) = eval Q w (child i a) :=
    eval_max_right P Q w (child i a)
  conv_lhs => rw [eval, maximum_gate_right]
  conv_rhs => rw [eval]
  cases Q.gates i <;> simp [Gate.offset, List.map_map, Function.comp_def, prior]
termination_by i.val
decreasing_by exact child_lt _ _

private theorem eval_maximum (P : Circuit V s) (Q : Circuit V t) (w : V → ℝ) :
    eval (maximumCircuit P Q) w (maximumCircuit P Q).output = max (eval P w P.output) (eval Q w Q.output) := by
  have shape : (maximumCircuit P Q).gates (maximumCircuit P Q).output =
      .maximum (P.output.castAdd t) (Fin.natAdd s Q.output) := maximum_gate_output P Q
  rw [eval, shape]
  change max (eval (maximumCircuit P Q) w (maxLeft t P.output))
    (eval (maximumCircuit P Q) w (maxRight s Q.output)) = _
  rw [eval_max_left, eval_max_right]

private theorem maximum_readCount (P : Circuit V s) (Q : Circuit V t) :
    (maximumCircuit P Q).readCount = P.readCount+Q.readCount+2 := by
  simp only [Circuit.readCount, maximumCircuit, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right,
    Gate.offset_readCount]
  norm_num [Gate.readCount]
  rfl

private theorem maximum_parameters (P : Circuit V s) (Q : Circuit V t) :
    (maximumCircuit P Q).parameters = P.parameters ++ Q.parameters := by
  unfold Circuit.parameters
  rw [List.ofFn_add (n:=s+t) (m:=1), List.ofFn_add (n:=s) (m:=t)]
  simp only [List.flatten_append, List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil,
    List.append_nil]
  change ((List.ofFn fun i : Fin s => ((maximumCircuit P Q).gates (maxLeft t i)).parameters).flatten ++
      (List.ofFn fun i : Fin t => ((maximumCircuit P Q).gates (maxRight s i)).parameters).flatten) ++
      ((maximumCircuit P Q).gates (Fin.natAdd (s+t) (0 : Fin 1))).parameters = _
  have tail : ((maximumCircuit P Q).gates (Fin.natAdd (s+t) (0 : Fin 1))).parameters = [] := by
    simp [maximum_gate_output, Gate.parameters]
  simp only [maximum_gate_left, maximum_gate_right, Gate.offset_parameters, tail, List.append_nil]

private theorem descriptionBound_maximum {P : Circuit V s} {Q : Circuit V t} {a b : ℕ}
    (left : DescriptionBound P a) (right : DescriptionBound Q b) :
    DescriptionBound (maximumCircuit P Q) (a+b+2) := by
  constructor
  · have hP := left.gates
    have hQ := right.gates
    omega
  · rw [maximum_readCount]
    have hP := left.references
    have hQ := right.references
    omega
  · rw [maximum_parameters]
    have hP := left.denominatorBits
    have hQ := right.denominatorBits
    simp only [List.map_append, List.sum_append]
    omega
  · intro p member
    rw [maximum_parameters, List.mem_append] at member
    rcases member with pL | pR
    · exact (left.numeratorAbs p pL).trans (Nat.pow_le_pow_right (by decide) (by omega))
    · exact (right.numeratorAbs p pR).trans (Nat.pow_le_pow_right (by decide) (by omega))

private theorem exists_circuit_maximum (n S : ℕ) (f : Fin (n+1) → (V → ℝ) → ℝ)
    (parts : ∀ i, ∃ (r : ℕ) (D : Circuit V r), DescriptionBound D S ∧
      ∀ w, eval D w D.output = f i w) :
    ∃ (s : ℕ) (C : Circuit V s), DescriptionBound C ((n+1)*(S+2)) ∧
      ∀ w, (∀ i, f i w ≤ eval C w C.output) ∧ ∃ i, eval C w C.output = f i w := by
  induction n with
  | zero =>
    obtain ⟨s, P, cost, computes⟩ := parts 0
    refine ⟨s, P, descriptionBound_le cost (by omega), fun w => ⟨?_, ⟨0, computes w⟩⟩⟩
    intro i
    have onlyIndex : i = 0 := by
      apply Fin.ext
      change i.val = 0
      have := i.isLt
      omega
    rw [onlyIndex, computes w]
  | succ n ih =>
    obtain ⟨s, P, costP, computesP⟩ := parts 0
    obtain ⟨t, Q, costQ, computesQ⟩ := ih (fun i w => f i.succ w) (fun i => parts i.succ)
    refine ⟨s+t+1, maximumCircuit P Q, ?_, ?_⟩
    · have cost := descriptionBound_maximum costP costQ
      have exactCost : S + (n+1)*(S+2) + 2 = (n+1+1)*(S+2) := by ring
      simpa only [exactCost] using cost
    · intro w
      rw [eval_maximum, computesP w]
      obtain ⟨upper, i, realizes⟩ := computesQ w
      constructor
      · intro j
        refine Fin.cases ?_ (fun i => ?_) j
        · exact le_max_left _ _
        · exact (upper i).trans (le_max_right _ _)
      · by_cases le : eval Q w Q.output ≤ f 0 w
        · exact ⟨0, max_eq_left le⟩
        · exact ⟨i.succ, (max_eq_right (le_of_not_ge le)).trans realizes⟩

private def maskWeight (b : Bool) : Weight := integerWeight (if b then 1 else 0)

private theorem maskWeight_den (b : Bool) : (maskWeight b).val.den = 1 := by
  cases b <;> decide

private theorem maskWeight_num (b : Bool) : (maskWeight b).val.num.natAbs ≤ 1 := by
  cases b <;> decide

private def scoreCircuitOn {n : ℕ} (inputAt : Fin n → V) (flags : V → Bool) : Circuit V (n+1) where
  gates := Fin.addCases (motive := fun i => Gate V i.val)
    (fun i : Fin n => .input (inputAt i))
    (fun i => Fin.cases (motive := fun j : Fin 1 => Gate V (n+j.val))
      (.affine 0 (List.ofFn fun k : Fin n => (k, maskWeight (flags (inputAt k)))))
      (fun z => Fin.elim0 z) i)
  output := Fin.last n

private theorem score_gate_input {n : ℕ} (inputAt : Fin n → V) (flags : V → Bool) (i : Fin n) :
    (scoreCircuitOn inputAt flags).gates (i.castAdd 1) = .input (inputAt i) := by
  simp only [scoreCircuitOn, Fin.addCases_left]

private theorem score_gate_final {n : ℕ} (inputAt : Fin n → V) (flags : V → Bool) :
    (scoreCircuitOn inputAt flags).gates (Fin.natAdd n (0 : Fin 1)) =
      .affine 0 (List.ofFn fun k : Fin n => (k, maskWeight (flags (inputAt k)))) := by
  simp [scoreCircuitOn]

private theorem eval_scoreCircuitOn {n : ℕ} (inputAt : Fin n → V) (flags : V → Bool) (w : V → ℝ) :
    eval (scoreCircuitOn inputAt flags) w (scoreCircuitOn inputAt flags).output =
      ∑ i, w (inputAt i) * point flags (inputAt i) := by
  have final : (scoreCircuitOn inputAt flags).gates (scoreCircuitOn inputAt flags).output =
      .affine 0 (List.ofFn fun k : Fin n => (k, maskWeight (flags (inputAt k)))) :=
    score_gate_final inputAt flags
  have value (i : Fin n) :
      eval (scoreCircuitOn inputAt flags) w (child (scoreCircuitOn inputAt flags).output i) =
        w (inputAt i) := by
    change eval (scoreCircuitOn inputAt flags) w (i.castAdd 1) = _
    rw [eval, score_gate_input]
  rw [eval, final]
  simp only [Rat.cast_zero, zero_add, List.map_ofFn, List.sum_ofFn, Function.comp_def, value]
  apply Finset.sum_congr rfl
  intro i _
  cases hit : flags (inputAt i) <;> simp [maskWeight, integerWeight, point, hit]

private theorem score_readCount {n : ℕ} (inputAt : Fin n → V) (flags : V → Bool) :
    (scoreCircuitOn inputAt flags).readCount = n := by
  simp only [Circuit.readCount, Fin.sum_univ_add, score_gate_input, Gate.readCount,
    Finset.sum_const_zero, zero_add]
  rw [Fin.sum_univ_one, score_gate_final]
  simp

private theorem score_parameters {n : ℕ} (inputAt : Fin n → V) (flags : V → Bool) :
    (scoreCircuitOn inputAt flags).parameters = 0 :: List.ofFn (fun i => (maskWeight (flags (inputAt i))).val) := by
  unfold Circuit.parameters
  rw [List.ofFn_add (n := n) (m := 1)]
  simp only [List.flatten_append, List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil,
    List.append_nil]
  change ((List.ofFn fun i : Fin n => ((scoreCircuitOn inputAt flags).gates (i.castAdd 1)).parameters).flatten ++
    ((scoreCircuitOn inputAt flags).gates (Fin.natAdd n (0 : Fin 1))).parameters) = _
  simp only [score_gate_input, score_gate_final, Gate.parameters, List.map_ofFn, Function.comp_def]
  have emptyPrefix : ∀ k : ℕ, (List.ofFn (fun _ : Fin k => ([] : List ℚ))).flatten = [] := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simpa only [List.ofFn_succ, List.flatten_cons, List.nil_append] using ih
  rw [emptyPrefix, List.nil_append]

private theorem descriptionBound_score {n : ℕ} (inputAt : Fin n → V) (flags : V → Bool) :
    DescriptionBound (scoreCircuitOn inputAt flags) (n+1) := by
  constructor
  · rfl
  · rw [score_readCount]
    omega
  · rw [score_parameters]
    simp [Function.comp_def, maskWeight_den, List.ofFn_const, Nat.add_comm]
  · intro a member
    rw [score_parameters, List.mem_cons] at member
    rcases member with rfl | hs
    · simp
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hs
      exact (maskWeight_num _).trans (by simp [Nat.one_le_two_pow])

private theorem exists_score_circuit [Fintype V] (flags : V → Bool) :
    ∃ (s : ℕ) (C : Circuit V s), DescriptionBound C (Fintype.card V+1) ∧
      ∀ w, eval C w C.output = weightedScore w (point flags) := by
  let inputAt := (Fintype.equivFin V).symm
  refine ⟨Fintype.card V+1, scoreCircuitOn inputAt flags, descriptionBound_score inputAt flags, ?_⟩
  intro w
  rw [eval_scoreCircuitOn]
  exact Fintype.sum_equiv inputAt _ _ (fun _ => rfl)

/-- Maximization over a nonempty list containing every perfect cover gives an exact optimizer. -/
theorem exists_listed_cover_optimizer (B : Finset Triple) {m : ℕ} (listed : Fin m → ↥B → Bool)
    (positive : 0 < m) (valid : ∀ i, Satisfies (listed i) (perfectCNF B))
    (complete : ∀ b, Satisfies b (perfectCNF B) → ∃ i, listed i = b) :
    ∃ (s : ℕ) (C : Circuit ↥B s), DescriptionBound C (m*(B.card+3)) ∧
      ApproximatesOneTwo B (fun w => eval C w C.output) 0 := by
  cases m with
  | zero => omega
  | succ n =>
    have parts (i : Fin (n+1)) : ∃ (r : ℕ) (D : Circuit ↥B r), DescriptionBound D (B.card+1) ∧
        ∀ w, eval D w D.output = weightedScore w (point (listed i)) := by
      simpa only [Fintype.card_coe] using exists_score_circuit (listed i)
    obtain ⟨s, C, cost, computes⟩ :=
      exists_circuit_maximum n (B.card+1) (fun i w => weightedScore w (point (listed i))) parts
    refine ⟨s, C, (by simpa only [Nat.add_assoc] using cost), ?_⟩
    intro w _
    obtain ⟨upper, i, realizes⟩ := computes w
    constructor
    · intro b fit
      obtain ⟨j,rfl⟩ := complete b fit
      simpa only [add_zero] using upper j
    · exact ⟨listed i, valid i, by simpa only [add_zero] using realizes.le⟩

end PEqualNP.ResolutionCover.ExplicitReal
