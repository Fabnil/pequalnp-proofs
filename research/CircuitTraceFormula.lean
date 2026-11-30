import ResolutionWidthTripleCover

namespace PEqualNP.SparseDegree.TraceFormula

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (FanInTwo)
open PEqualNP.MetaComplexity.NestedCover (ReadsBack gateAt)
open PEqualNP.SparseTriples (Formula Satisfies occurrences)

private def constantClauses {α : Type} (out : α) (value : Bool) :
    Fin 3 → List (α × Bool) :=
  fun _ => [(out, value)]

private def unaryClauses {α : Type} (out a : α) (negate : Bool) :
    Fin 3 → List (α × Bool) :=
  ![[(a, false), (out, !negate)], [(a, true), (out, negate)],
    [(a, false), (out, !negate)]]

private def binaryClauses {α : Type} (out a b : α) (isAnd : Bool) :
    Fin 3 → List (α × Bool) :=
  ![[(a, !isAnd), (b, !isAnd), (out, isAnd)],
    [(a, isAnd), (out, !isAnd)], [(b, isAnd), (out, !isAnd)]]

private def gateClauses {α : Type} (out : α) (op : GateOp) (inputs : List α) :
    Fin 3 → List (α × Bool) :=
  match op, inputs with
  | .and, [] => constantClauses out true
  | .and, [a] => unaryClauses out a false
  | .and, a :: b :: _ => binaryClauses out a b true
  | .or, [] => constantClauses out false
  | .or, [a] => unaryClauses out a false
  | .or, a :: b :: _ => binaryClauses out a b false
  | .not, [] => constantClauses out true
  | .not, a :: _ => unaryClauses out a true
  | _, _ => constantClauses out false

private def accepts {α : Type} (Y : α → Bool) (clause : List (α × Bool)) : Prop :=
  clause.any (fun p => Y p.1 == p.2)

private theorem accepts_nil {α : Type} (Y : α → Bool) : ¬ accepts Y [] := by
  simp [accepts]

private theorem accepts_cons {α : Type} (Y : α → Bool) (p : α × Bool)
    (rest : List (α × Bool)) : accepts Y (p :: rest) ↔ Y p.1 = p.2 ∨ accepts Y rest := by
  simp only [accepts, List.any_cons, Bool.or_eq_true, beq_iff_eq]

private theorem constant_correct {α : Type} (Y : α → Bool) (out : α) (value : Bool) :
    (∀ h, accepts Y (constantClauses out value h)) ↔ Y out = value := by
  simp [constantClauses, accepts_cons, accepts_nil]

private theorem unary_correct {α : Type} (Y : α → Bool) (out a : α) (negate : Bool) :
    (∀ h, accepts Y (unaryClauses out a negate h)) ↔
      Y out = (if negate then !Y a else Y a) := by
  cases negate <;> cases ha : Y a <;> cases ho : Y out <;>
    simp [unaryClauses, accepts_cons, accepts_nil, Fin.forall_fin_succ, ha, ho]

private theorem binary_correct {α : Type} (Y : α → Bool) (out a b : α) (isAnd : Bool) :
    (∀ h, accepts Y (binaryClauses out a b isAnd h)) ↔
      Y out = (if isAnd then Y a && Y b else Y a || Y b) := by
  cases isAnd <;> cases ha : Y a <;> cases hb : Y b <;> cases ho : Y out <;>
    simp [binaryClauses, accepts_cons, accepts_nil, Fin.forall_fin_succ, ha, hb, ho]

private theorem gate_correct {α : Type} (Y : α → Bool) (out : α) (op : GateOp)
    (inputs : List α) (hop : op = .and ∨ op = .or ∨ op = .not) (arity : inputs.length ≤ 2) :
    (∀ h, accepts Y (gateClauses out op inputs h)) ↔
      Y out = op.eval (inputs.map Y) := by
  rcases hop with rfl | rfl | rfl
  · cases inputs with
    | nil => simpa [gateClauses, GateOp.eval] using constant_correct Y out true
    | cons a rest =>
      cases rest with
      | nil => simpa [gateClauses, GateOp.eval] using unary_correct Y out a false
      | cons b tail =>
        have empty : tail = [] := by
          cases tail with
          | nil => rfl
          | cons c more => simp at arity
        subst tail
        simpa [gateClauses, GateOp.eval] using binary_correct Y out a b true
  · cases inputs with
    | nil => simpa [gateClauses, GateOp.eval] using constant_correct Y out false
    | cons a rest =>
      cases rest with
      | nil => simpa [gateClauses, GateOp.eval] using unary_correct Y out a false
      | cons b tail =>
        have empty : tail = [] := by
          cases tail with
          | nil => rfl
          | cons c more => simp at arity
        subst tail
        simpa [gateClauses, GateOp.eval] using binary_correct Y out a b false
  · cases inputs with
    | nil => simpa [gateClauses, GateOp.eval] using constant_correct Y out true
    | cons a rest => simpa [gateClauses, GateOp.eval] using unary_correct Y out a true

private theorem gate_occurrences {α : Type} (out : α) (op : GateOp) (inputs : List α) :
    (∑ h : Fin 3, (gateClauses out op inputs h).length) ≤ 7 := by
  cases inputs with
  | nil => cases op <;>
      simp [gateClauses, constantClauses]
  | cons a rest =>
    cases rest with
    | nil => cases op <;>
        simp [gateClauses, constantClauses, unaryClauses, Fin.sum_univ_three]
    | cons b tail => cases op <;>
        simp [gateClauses, constantClauses, unaryClauses, binaryClauses, Fin.sum_univ_three]

private theorem gate_nonempty {α : Type} (out : α) (op : GateOp) (inputs : List α)
    (h : Fin 3) : 0 < (gateClauses out op inputs h).length := by
  cases inputs with
  | nil => cases op <;> simp [gateClauses, constantClauses]
  | cons a rest =>
    cases rest with
    | nil => cases op <;> fin_cases h <;> simp [gateClauses, constantClauses, unaryClauses]
    | cons b tail =>
      cases op <;> fin_cases h <;>
        simp [gateClauses, constantClauses, unaryClauses, binaryClauses]

def clauseCount (C : Circuit) : Nat := C.size * 3

def pins (n : Nat) (C : Circuit) : Finset (Fin (n + C.size)) :=
  Finset.univ.image (Fin.castAdd C.size)

private def readRef (n : Nat) (C : Circuit) (j : Fin C.size) (i : Nat) : Fin (n + C.size) :=
  ⟨i % (n + C.size), Nat.mod_lt _ (by have := j.isLt; omega)⟩

private def gateInputs (n : Nat) (C : Circuit) (j : Fin C.size) : List (Fin (n + C.size)) :=
  (C.gates.get j).inputs.map (readRef n C j)

private def clausesAt (n : Nat) (C : Circuit) (j : Fin C.size) :
    Fin 3 → List (Fin (n + C.size) × Bool) :=
  gateClauses (Fin.natAdd n j) (C.gates.get j).op (gateInputs n C j)

private def clauseIndex (C : Circuit) : Fin C.size × Fin 3 ≃ Fin (clauseCount C) :=
  finProdFinEquiv

private def clauseAt (n : Nat) (C : Circuit) (h : Fin (clauseCount C)) :
    List (Fin (n + C.size) × Bool) :=
  let pair := (clauseIndex C).symm h
  clausesAt n C pair.1 pair.2

def lengths (n : Nat) (C : Circuit) (h : Fin (clauseCount C)) : Nat :=
  (clauseAt n C h).length

def formula (n : Nat) (C : Circuit) : Formula (n + C.size) (clauseCount C) (lengths n C) :=
  fun h j => (clauseAt n C h).get j

theorem lengths_positive (n : Nat) (C : Circuit) (h : Fin (clauseCount C)) :
    0 < lengths n C h :=
  gate_nonempty _ _ _ _

theorem occurrences_le (n : Nat) (C : Circuit) : occurrences (lengths n C) ≤ 7 * C.size := by
  unfold occurrences lengths clauseAt
  calc
    (∑ h : Fin (clauseCount C),
        (clausesAt n C ((clauseIndex C).symm h).1 ((clauseIndex C).symm h).2).length) =
        ∑ p : Fin C.size × Fin 3, (clausesAt n C p.1 p.2).length :=
      (clauseIndex C).symm.sum_comp (fun p => (clausesAt n C p.1 p.2).length)
    _ = ∑ j : Fin C.size, ∑ h : Fin 3, (clausesAt n C j h).length :=
      Fintype.sum_prod_type _
    _ ≤ ∑ _ : Fin C.size, 7 := Finset.sum_le_sum (fun j _ => gate_occurrences _ _ _)
    _ = 7 * C.size := by simp [Nat.mul_comm]

private theorem indexed_clause_iff {α : Type} (Y : α → Bool) (l : List (α × Bool)) :
    (∃ j : Fin l.length, Y (l.get j).1 = (l.get j).2) ↔ accepts Y l := by
  simp only [accepts, List.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨j, h⟩
    exact ⟨l.get j, List.get_mem l j, h⟩
  · rintro ⟨p, hm, h⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hm
    exact ⟨⟨j,hj⟩,h⟩

private theorem reads_before {n : Nat} {C : Circuit} (back : ReadsBack n C)
    (j : Fin C.size) (i : Nat) (h : i ∈ (C.gates.get j).inputs) :
    i < n + j.val := by
  have atIndex : gateAt C j.val = C.gates.get j := by
    unfold gateAt
    rw [List.getD_eq_getElem _ _ j.isLt]
    rfl
  apply back j.val j.isLt
  simpa only [atIndex] using h

private theorem gate_operand_value {n : Nat} {C : Circuit} (back : ReadsBack n C)
    (Y : Fin (n + C.size) → Bool) (j : Fin C.size) :
    (gateInputs n C j).map Y =
      (C.gates.get j).inputs.map (fun i => (List.ofFn Y).getD i false) := by
  simp only [gateInputs, List.map_map]
  apply List.map_congr_left
  intro i hi
  have before := reads_before back j i hi
  have inside : i < n + C.size := by have := j.isLt; omega
  have idRef : readRef n C j i = ⟨i, inside⟩ := Fin.ext (Nat.mod_eq_of_lt inside)
  change Y (readRef n C j i) = _
  rw [idRef, List.getD_eq_getElem _ _ (by simpa using inside), List.getElem_ofFn]

def CorrectTrace (n : Nat) (C : Circuit) (X Y : Fin (n + C.size) → Bool) : Prop :=
  (∀ i : Fin n, Y (Fin.castAdd C.size i) = X (Fin.castAdd C.size i)) ∧
    ∀ j : Fin C.size, Y (Fin.natAdd n j) =
      (C.gates.get j).op.eval ((C.gates.get j).inputs.map (fun i => (List.ofFn Y).getD i false))

theorem satisfies_iff {n : Nat} {C : Circuit} (fan : FanInTwo C) (back : ReadsBack n C)
    (X Y : Fin (n + C.size) → Bool) :
    Satisfies (pins n C) (formula n C) X Y ↔ CorrectTrace n C X Y := by
  have gateCheck (j : Fin C.size) :
      (∀ h, accepts Y (clausesAt n C j h)) ↔
        Y (Fin.natAdd n j) =
          (C.gates.get j).op.eval ((C.gates.get j).inputs.map (fun i => (List.ofFn Y).getD i false)) := by
    have shape := fan (C.gates.get j) (List.get_mem C.gates j)
    have allowed : (C.gates.get j).op = .and ∨ (C.gates.get j).op = .or ∨
        (C.gates.get j).op = .not := by
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using shape.1
    have arity : (gateInputs n C j).length ≤ 2 := by simpa [gateInputs] using shape.2
    unfold clausesAt
    rw [gate_correct Y _ _ _ allowed arity, gate_operand_value back Y j]
  constructor
  · intro h
    refine ⟨fun i => h.1 _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩), ?_⟩
    intro j
    apply (gateCheck j).mp
    intro k
    let a := clauseIndex C (j,k)
    have row := (indexed_clause_iff Y (clauseAt n C a)).mp (h.2 a)
    simpa [clauseAt, a] using row
  · intro h
    constructor
    · intro i hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
      exact h.1 j
    · intro a
      apply (indexed_clause_iff Y (clauseAt n C a)).mpr
      exact (gateCheck ((clauseIndex C).symm a).1).mpr
        (h.2 ((clauseIndex C).symm a).1) ((clauseIndex C).symm a).2

def computedTrace (n : Nat) (C : Circuit) (X : Fin (n + C.size) → Bool)
    (j : Fin (n + C.size)) : Bool :=
  (C.wires (List.ofFn (fun i : Fin n => X (Fin.castAdd C.size i)))).getD j.val false

private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem step_length (w : List Bool) (g : Gate) : (step w g).length = w.length + 1 := by
  simp [step]

private theorem keep (gs : List Gate) (w : List Bool) {i : Nat} (hi : i < w.length) :
    (gs.foldl step w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    rw [List.foldl_cons, ih (step w g) (by rw [step_length]; omega)]
    exact List.getD_append _ _ _ _ hi

private theorem fold_gate (gs : List Gate) (w : List Bool) (j : Fin gs.length)
    (before : ∀ i ∈ (gs.get j).inputs, i < w.length + j.val) :
    (gs.foldl step w).getD (w.length + j.val) false =
      (gs.get j).op.eval ((gs.get j).inputs.map fun i => (gs.foldl step w).getD i false) := by
  induction gs generalizing w with
  | nil => exact Fin.elim0 j
  | cons g gs ih =>
    revert before
    refine Fin.cases ?_ (fun k => ?_) j
    · intro before
      change ∀ i ∈ g.inputs, i < _ at before
      simp only [Fin.val_zero, Nat.add_zero] at before
      change (gs.foldl step (step w g)).getD w.length false =
        g.op.eval (g.inputs.map fun i => (gs.foldl step (step w g)).getD i false)
      rw [keep gs (step w g) (by rw [step_length]; omega)]
      have inputs : (g.inputs.map fun i => (gs.foldl step (step w g)).getD i false) =
          g.inputs.map (fun i => w.getD i false) := by
        apply List.map_congr_left
        intro i hi
        have earlier := before i hi
        rw [keep gs (step w g) (by rw [step_length]; omega)]
        exact List.getD_append _ _ _ _ earlier
      rw [inputs]
      simp [step]
    · intro before
      have offset : w.length + k.succ.val = (step w g).length + k.val := by
        simp only [step_length, Fin.val_succ]
        omega
      change ∀ i ∈ (gs.get k).inputs, i < w.length + k.succ.val at before
      change (gs.foldl step (step w g)).getD (w.length + k.succ.val) false =
        (gs.get k).op.eval ((gs.get k).inputs.map fun i =>
          (gs.foldl step (step w g)).getD i false)
      rw [offset] at before ⊢
      exact ih (step w g) k before

theorem computed_correct {n : Nat} {C : Circuit} (back : ReadsBack n C)
    (X : Fin (n + C.size) → Bool) : CorrectTrace n C X (computedTrace n C X) := by
  let w := List.ofFn (fun i : Fin n => X (Fin.castAdd C.size i))
  have len : w.length = n := by simp [w]
  constructor
  · intro i
    change (C.gates.foldl step w).getD i.val false = X (Fin.castAdd C.size i)
    have bound : i.val < w.length := by simpa only [len] using i.isLt
    rw [keep C.gates w bound, List.getD_eq_getElem _ _ bound]
    exact List.getElem_ofFn (i := i.val) _
  · intro j
    have actual := fold_gate C.gates w j (by simpa only [len] using reads_before back j)
    rw [len] at actual
    change (C.gates.foldl step w).getD (n + j.val) false =
      (C.gates.get j).op.eval ((C.gates.get j).inputs.map fun i =>
        (List.ofFn (computedTrace n C X)).getD i false)
    rw [actual]
    congr 1
    apply List.map_congr_left
    intro i hi
    have before := reads_before back j i hi
    have inside : i < n + C.size := by have := j.isLt; omega
    rw [List.getD_eq_getElem (List.ofFn (computedTrace n C X)) _ (by simpa using inside),
      List.getElem_ofFn]
    rfl

theorem correct_unique {n : Nat} {C : Circuit} (back : ReadsBack n C)
    {X Y Z : Fin (n + C.size) → Bool} (hy : CorrectTrace n C X Y)
    (hz : CorrectTrace n C X Z) : Y = Z := by
  have agree (w : Nat) : ∀ hw : w < n + C.size, Y ⟨w, hw⟩ = Z ⟨w, hw⟩ := by
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      intro hw
      by_cases raw : w < n
      · exact (hy.1 ⟨w, raw⟩).trans (hz.1 ⟨w, raw⟩).symm
      · let j : Fin C.size := ⟨w - n, by omega⟩
        have pos : Fin.natAdd n j = (⟨w, hw⟩ : Fin (n + C.size)) := by
          apply Fin.ext
          change n + (w - n) = w
          omega
        have operands : (C.gates.get j).inputs.map (fun i => (List.ofFn Y).getD i false) =
            (C.gates.get j).inputs.map (fun i => (List.ofFn Z).getD i false) := by
          apply List.map_congr_left
          intro i hi
          have earlier := reads_before back j i hi
          change i < n + (w - n) at earlier
          have lt : i < w := by omega
          have inside := Nat.lt_trans lt hw
          rw [List.getD_eq_getElem _ _ (by simpa using inside), List.getElem_ofFn,
            List.getD_eq_getElem _ _ (by simpa using inside), List.getElem_ofFn]
          exact ih i lt inside
        rw [←pos, hy.2 j, hz.2 j, operands]
  exact funext (fun j => agree j.val j.isLt)

theorem satisfies_trace {n : Nat} {C : Circuit} (fan : FanInTwo C) (back : ReadsBack n C)
    (X : Fin (n + C.size) → Bool) : Satisfies (pins n C) (formula n C) X (computedTrace n C X) :=
  (satisfies_iff fan back X _).mpr (computed_correct back X)

theorem satisfying_trace {n : Nat} {C : Circuit} (fan : FanInTwo C) (back : ReadsBack n C)
    (X Y : Fin (n + C.size) → Bool) (h : Satisfies (pins n C) (formula n C) X Y) :
    Y = computedTrace n C X :=
  correct_unique back ((satisfies_iff fan back X Y).mp h) (computed_correct back X)

theorem unique_satisfying_trace {n : Nat} {C : Circuit} (fan : FanInTwo C) (back : ReadsBack n C)
    (X : Fin (n + C.size) → Bool) : ∃! Y, Satisfies (pins n C) (formula n C) X Y :=
  ⟨computedTrace n C X, satisfies_trace fan back X, fun Y h => satisfying_trace fan back X Y h⟩

private theorem gate_length_le_three {α : Type} (out : α) (op : GateOp) (inputs : List α)
    (h : Fin 3) : (gateClauses out op inputs h).length ≤ 3 := by
  cases inputs with
  | nil => cases op <;> simp [gateClauses,constantClauses]
  | cons a rest =>
    cases rest with
    | nil => cases op <;> fin_cases h <;> simp [gateClauses,constantClauses,unaryClauses]
    | cons b tail => cases op <;> fin_cases h <;>
        simp [gateClauses,constantClauses,unaryClauses,binaryClauses]

theorem lengths_le_three (n : Nat) (C : Circuit) (h : Fin (clauseCount C)) :
    lengths n C h ≤ 3 :=
  gate_length_le_three _ _ _ _

end PEqualNP.SparseDegree.TraceFormula
