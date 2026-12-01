import ResolutionInterpolationTape

namespace PEqualNP.ProofComplexity.PathInterpolation

open scoped Classical

variable {V : Type} [DecidableEq V] {G A T B : Set (Clause V)} {s : ℕ}

private theorem parent_last (i : Fin s) : parent (Fin.last s) i = i.castSucc := rfl

private theorem parent_castSucc (j : Fin s) (i : Fin j.val) :
    parent j.castSucc i = (parent j i).castSucc := rfl

private def appendLine (D : Trace A T B s) (C : Clause V) (r : Rule V s)
    (valid : r.Valid D.clause C A T B) : Trace A T B (s+1) := by
  let next (i : Fin (s+1)) : Clause V := Fin.lastCases C D.clause i
  let rule (i : Fin (s+1)) := Fin.lastCases (motive:=fun j => Rule V j.val) r D.rule i
  refine ⟨next,rule,fun g => ?_⟩
  refine Fin.lastCases (motive:=fun i => (rule i).Valid (fun a => next (parent i a)) (next i) A T B)
    ?_ ?_ g
  · simpa only [rule,next,Fin.lastCases_last,parent_last,Fin.lastCases_castSucc] using valid
  · intro i
    simpa only [rule,next,Fin.lastCases_castSucc,parent_castSucc,Fin.val_castSucc] using D.valid i

private theorem appendLine_ofFn (D : Trace A T B s) (C : Clause V) (r : Rule V s)
    (valid : r.Valid D.clause C A T B) :
    List.ofFn (appendLine D C r valid).clause = List.ofFn D.clause ++ [C] := by
  rw [List.ofFn_succ_last]
  simp [appendLine]

/-- Turn the repository's newest-first derivation into a single shared DAG
with exactly one line per original clause occurrence. -/
theorem exists_trace_of_derivation {π : List (Clause V)} (derived : IsDerivation G π) :
    ∃ D : Trace G ∅ ∅ π.length, List.ofFn D.clause = π.reverse := by
  induction derived with
  | nil =>
    exact ⟨⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩,rfl⟩
  | @ax before C _ member ih =>
    obtain ⟨D,previous⟩ := ih
    have valid : (Rule.axiomA : Rule V before.length).Valid D.clause C G ∅ ∅ := member
    refine ⟨appendLine D C .axiomA valid,?_⟩
    rw [appendLine_ofFn,previous,List.reverse_cons]
  | @res before C E R _ memC memE resolvent ih =>
    obtain ⟨D,previous⟩ := ih
    have locate (C' : Clause V) (mem : C' ∈ before) : ∃ i, D.clause i = C' := by
      apply (List.mem_ofFn' _ _).mp
      rw [previous,List.mem_reverse]
      exact mem
    obtain ⟨a,gotC⟩ := locate C memC
    obtain ⟨b,gotE⟩ := locate E memE
    obtain ⟨v,pos,neg,formed⟩ := resolvent
    have valid : (Rule.resolve v a b).Valid D.clause R G ∅ ∅ := by
      change (v,true) ∈ D.clause a ∧ (v,false) ∈ D.clause b ∧
        R = (D.clause a).erase (v,true) ∪ (D.clause b).erase (v,false)
      simpa only [gotC,gotE] using And.intro pos (And.intro neg formed)
    refine ⟨appendLine D R (.resolve v a b) valid,?_⟩
    rw [appendLine_ofFn,previous,List.reverse_cons]

/-- A refutation supplies one fixed tape, its original clause order, and
an output position for the empty clause. -/
theorem exists_tape_of_refutation {F : ℕ → Set (Clause V)} {π : List (Clause V)}
    (refutes : IsRefutation (⋃ i, F i) π) :
    ∃ D : Tape F π.length, List.ofFn D.trace.clause = π.reverse ∧ ∃ g, D.trace.clause g = ∅ := by
  obtain ⟨D,order⟩ := exists_trace_of_derivation refutes.1
  have assigned (g : Fin π.length) (form : D.rule g = .axiomA) : ∃ k, D.clause g ∈ F k := by
    have valid := D.valid g
    rw [form] at valid
    exact Set.mem_iUnion.mp valid
  let block (g : Fin π.length) : ℕ := if h : D.rule g = .axiomA then (assigned g h).choose else 0
  let tape : Tape F π.length := ⟨D,block,fun g h => by
    simpa only [block,dite_eq_left h] using (assigned g h).choose_spec⟩
  have empty : (∅ : Clause V) ∈ List.ofFn D.clause := by
    rw [order,List.mem_reverse]
    exact refutes.2
  exact ⟨tape,order,(List.mem_ofFn' _ _).mp empty⟩

end PEqualNP.ProofComplexity.PathInterpolation
