import CircuitTraceFormula
import PEqualNP.Outside.L_lib_823

namespace PEqualNP.ResolutionCover.CircuitTrace

open PEqualNP.CircuitLowerBounds (Circuit)
open PEqualNP.MetaComplexity (FanInTwo)
open PEqualNP.MetaComplexity.NestedCover (ReadsBack)
open PEqualNP.SparseDegree

variable {n N : ℕ} {C : Circuit}

private def traceClause (N : ℕ) (C : Circuit) (h : Fin (TraceFormula.clauseCount C)) : Search.Clause :=
  List.ofFn fun j : Fin (TraceFormula.lengths N C h) =>
    let literal := TraceFormula.formula N C h j
    (literal.1.val,literal.2)

private def traceCNF (N : ℕ) (C : Circuit) : Search.CNF := List.ofFn (traceClause N C)

/-- Require a consistent trace and a true value at the designated output. -/
def circuitAcceptCNF (N : ℕ) (C : Circuit) (out : C.output < N+C.size) : Search.CNF :=
  traceCNF N C ++ [[((⟨C.output,out⟩ : Fin (N+C.size)).val,true)]]

theorem circuitAcceptCNF_length (N : ℕ) (C : Circuit) (out : C.output < N+C.size) :
    (circuitAcceptCNF N C out).length = 3*C.size+1 := by
  have core : (traceCNF N C).length = TraceFormula.clauseCount C := List.length_ofFn
  simp only [circuitAcceptCNF,List.length_append,core,List.length_singleton,
    TraceFormula.clauseCount]
  omega

theorem circuitAcceptCNF_width (N : ℕ) (C : Circuit) (out : C.output < N+C.size) :
    Search.IsKCNF 3 (circuitAcceptCNF N C out) := by
  intro c found
  rcases List.mem_append.mp found with trace | last
  · obtain ⟨h,rfl⟩ := List.mem_ofFn.mp trace
    simpa only [traceClause,List.length_ofFn] using TraceFormula.lengths_le_three N C h
  · obtain rfl := List.mem_singleton.mp last
    simp

theorem circuitAcceptCNF_variables (N : ℕ) (C : Circuit) (out : C.output < N+C.size) :
    ∀ c ∈ circuitAcceptCNF N C out, ∀ l ∈ c, l.1 < N+C.size := by
  intro c found l used
  rcases List.mem_append.mp found with trace | last
  · obtain ⟨h,rfl⟩ := List.mem_ofFn.mp trace
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp used
    exact (TraceFormula.formula N C h j).1.isLt
  · obtain rfl := List.mem_singleton.mp last
    obtain rfl := List.mem_singleton.mp used
    exact out

private theorem traceClause_eval_iff (N : ℕ) (C : Circuit) (σ : Search.Assignment)
    (h : Fin (TraceFormula.clauseCount C)) :
    Search.Clause.eval σ (traceClause N C h) = true ↔
      ∃ j : Fin (TraceFormula.lengths N C h),
        σ ((TraceFormula.formula N C h j).1.val) = (TraceFormula.formula N C h j).2 := by
  simp only [traceClause,Search.Clause.eval,List.any_eq_true,List.mem_ofFn,Search.Literal.eval,
    beq_iff_eq]
  constructor
  · rintro ⟨l,⟨j,rfl⟩,used⟩
    exact ⟨j,used⟩
  · rintro ⟨j,used⟩
    exact ⟨_,⟨j,rfl⟩,used⟩

private theorem traceCNF_eval_iff (N : ℕ) (C : Circuit) (σ : Search.Assignment) :
    Search.CNF.eval σ (traceCNF N C) = true ↔
      SparseTriples.Satisfies (TraceFormula.pins N C) (TraceFormula.formula N C)
        (fun i => σ i.val) (fun i => σ i.val) := by
  simp only [traceCNF,Search.CNF.eval,List.all_eq_true]
  constructor
  · intro eval
    exact ⟨fun _ _ => rfl,fun h => (traceClause_eval_iff N C σ h).mp
      (eval _ (List.mem_ofFn.mpr ⟨h,rfl⟩))⟩
  · rintro ⟨_,clauses⟩ row mem
    obtain ⟨h,rfl⟩ := List.mem_ofFn.mp mem
    exact (traceClause_eval_iff N C σ h).mpr (clauses h)

private theorem accept_eval_components (N : ℕ) (C : Circuit) (out : C.output < N+C.size)
    (σ : Search.Assignment) : Search.CNF.eval σ (circuitAcceptCNF N C out) = true ↔
      Search.CNF.eval σ (traceCNF N C) = true ∧ σ C.output = true := by
  simp [circuitAcceptCNF,Search.CNF.eval,Search.Clause.eval,Search.Literal.eval,List.all_append,
    Bool.and_eq_true]

/-- Give every circuit wire its value under the proposed raw input. -/
def circuitTraceAssignment (C : Circuit) (w : Fin N → Bool) : Search.Assignment :=
  fun i => (C.wires (List.ofFn w)).getD i false

@[simp] theorem circuitTraceAssignment_raw (C : Circuit) (w : Fin N → Bool) (i : Fin N) :
    circuitTraceAssignment C w i.val = w i := by
  have bound : i.val < (List.ofFn w).length := by simp
  change (PEqualNP.Outside.L_lib_823.run C.gates (List.ofFn w)).getD i.val false = _
  rw [PEqualNP.Outside.L_lib_823.fa_run_getD _ _ _ bound,
    List.getD_eq_getElem _ _ bound,List.getElem_ofFn]

/-- A satisfying assignment has an accepting raw input and the unique
corresponding values on every trace variable. -/
theorem circuitAcceptCNF_eval_iff (fan : FanInTwo C) (back : ReadsBack N C)
    (out : C.output < N+C.size) (σ : Search.Assignment) :
    Search.CNF.eval σ (circuitAcceptCNF N C out) = true ↔
      C.eval (List.ofFn (fun i : Fin N => σ i.val)) = true ∧
      ∀ i : Fin (N+C.size), σ i.val = circuitTraceAssignment C (fun j : Fin N => σ j.val) i.val := by
  rw [accept_eval_components,traceCNF_eval_iff]
  let Y : Fin (N+C.size) → Bool := fun i => σ i.val
  constructor
  · rintro ⟨clauses,accept⟩
    have eq : Y = TraceFormula.computedTrace N C Y := TraceFormula.satisfying_trace fan back Y Y clauses
    have wires (i : Fin (N+C.size)) :
        σ i.val = circuitTraceAssignment C (fun j : Fin N => σ j.val) i.val := congrFun eq i
    have value := wires ⟨C.output,out⟩
    change σ C.output = C.eval (List.ofFn (fun i : Fin N => σ i.val)) at value
    exact ⟨value.symm.trans accept,wires⟩
  · rintro ⟨accept,wires⟩
    have eq : Y = TraceFormula.computedTrace N C Y := funext wires
    have trace : SparseTriples.Satisfies (TraceFormula.pins N C) (TraceFormula.formula N C) Y Y := by
      simpa only [← eq] using TraceFormula.satisfies_trace fan back Y
    have value := wires ⟨C.output,out⟩
    change σ C.output = C.eval (List.ofFn (fun i : Fin N => σ i.val)) at value
    exact ⟨trace,value.trans accept⟩

theorem circuitAcceptCNF_trace_unique (fan : FanInTwo C) (back : ReadsBack N C)
    (out : C.output < N+C.size) (w : Fin N → Bool) {σ : Search.Assignment}
    (raw : ∀ i : Fin N, σ i.val = w i) (valid : Search.CNF.eval σ (circuitAcceptCNF N C out) = true) :
    ∀ i : Fin (N+C.size), σ i.val = circuitTraceAssignment C w i.val := by
  have found := ((circuitAcceptCNF_eval_iff fan back out σ).mp valid).2
  rw [show (fun i : Fin N => σ i.val) = w from funext raw] at found
  exact found

theorem circuitAcceptCNF_eval_trace (fan : FanInTwo C) (back : ReadsBack N C)
    (out : C.output < N+C.size) (w : Fin N → Bool) (accept : C.eval (List.ofFn w) = true) :
    Search.CNF.eval (circuitTraceAssignment C w) (circuitAcceptCNF N C out) = true := by
  apply (circuitAcceptCNF_eval_iff fan back out _).mpr
  rw [show (fun i : Fin N => circuitTraceAssignment C w i.val) = w from
    funext (circuitTraceAssignment_raw C w)]
  exact ⟨accept,fun _ => rfl⟩

/-- Unit clauses pinning the first n raw variables to the supplied word. -/
def rawPrefixCNF (X : Fin n → Bool) : Search.CNF := List.ofFn fun i => [(i.val,X i)]

@[simp] theorem rawPrefixCNF_length (X : Fin n → Bool) : (rawPrefixCNF X).length = n := by
  simp [rawPrefixCNF]

theorem rawPrefixCNF_width (X : Fin n → Bool) : Search.IsKCNF 3 (rawPrefixCNF X) := by
  intro c mem
  obtain ⟨_,rfl⟩ := List.mem_ofFn.mp mem
  simp

theorem rawPrefixCNF_variables (X : Fin n → Bool) : ∀ c ∈ rawPrefixCNF X, ∀ l ∈ c, l.1 < n := by
  intro c found l used
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp found
  obtain rfl := List.mem_singleton.mp used
  exact i.isLt

theorem rawPrefixCNF_eval_iff (σ : Search.Assignment) (X : Fin n → Bool) :
    Search.CNF.eval σ (rawPrefixCNF X) = true ↔ ∀ i : Fin n, σ i.val = X i := by
  simp only [rawPrefixCNF,Search.CNF.eval,List.all_eq_true]
  constructor
  · intro laws i
    have clause := laws _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
    simpa [Search.Clause.eval,Search.Literal.eval] using clause
  · intro laws clause mem
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
    simpa [Search.Clause.eval,Search.Literal.eval] using laws i

theorem circuitAcceptCNF_with_prefix_width (N : ℕ) (C : Circuit)
    (out : C.output < N+C.size) (X : Fin n → Bool) :
    Search.IsKCNF 3 (circuitAcceptCNF N C out ++ rawPrefixCNF X) := by
  intro c occurs
  rcases List.mem_append.mp occurs with core | pin
  · exact circuitAcceptCNF_width N C out c core
  · exact rawPrefixCNF_width X c pin

/-- Prefix-pinned acceptance is satisfiability of the trace CNF precisely
when some extension of the prefix makes the circuit output true. -/
theorem circuitAcceptCNF_with_prefix_sat_iff (fan : FanInTwo C) (back : ReadsBack N C)
    (out : C.output < N+C.size) (room : n ≤ N) (X : Fin n → Bool) :
    Search.Satisfiable (circuitAcceptCNF N C out ++ rawPrefixCNF X) ↔
      ∃ w : Fin N → Bool, (∀ i : Fin n, w (i.castLE room) = X i) ∧ C.eval (List.ofFn w) = true := by
  have both (σ : Search.Assignment) :
      Search.CNF.eval σ (circuitAcceptCNF N C out ++ rawPrefixCNF X) = true ↔
      Search.CNF.eval σ (circuitAcceptCNF N C out) = true ∧ Search.CNF.eval σ (rawPrefixCNF X) = true := by
    simp only [Search.CNF.eval,List.all_append,Bool.and_eq_true]
  constructor
  · rintro ⟨σ,fit⟩
    obtain ⟨valid,pinned⟩ := (both σ).mp fit
    exact ⟨fun i => σ i.val,(rawPrefixCNF_eval_iff σ X).mp pinned,
      ((circuitAcceptCNF_eval_iff fan back out σ).mp valid).1⟩
  · rintro ⟨w,pins,accept⟩
    let σ := circuitTraceAssignment C w
    refine ⟨σ,(both σ).mpr ⟨circuitAcceptCNF_eval_trace fan back out w accept,?_⟩⟩
    exact (rawPrefixCNF_eval_iff σ X).mpr (fun i =>
      (circuitTraceAssignment_raw C w (i.castLE room)).trans (pins i))

end PEqualNP.ResolutionCover.CircuitTrace
