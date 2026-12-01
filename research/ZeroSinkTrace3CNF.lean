import ZeroSinkCut
import CircuitTraceFormula
import ParityWitnessGraph

namespace PEqualNP.ResolutionCover.SliceComparator.ZeroSinkTrace3CNF

open PEqualNP.CircuitLowerBounds (Circuit)
open PEqualNP.MetaComplexity (FanInTwo)
open PEqualNP.MetaComplexity.NestedCover (ReadsBack)
open PEqualNP.Outside.L_lib_823 (Cb Cmp Good run val)
open PEqualNP.SparseDegree
open ParityWitnessGraph (CNF Holds)

variable {n s g : ℕ}

abbrev State (n : ℕ) (C : Circuit) := LayeredWord (n+C.size)
abbrev Ports (n : ℕ) (C : Circuit) := Fin (n+C.size) ⊕ Fin (n+C.size)
abbrev OutputLive (n : ℕ) (C : Circuit) := C.output < n+n+C.size

def raw (C : Circuit) (X : State n C) : LayeredWord n := fun i => X (i.castAdd C.size)

private def tracePort (n : ℕ) (C : Circuit) : Fin (n+n+C.size) → Ports n C :=
  Fin.addCases
    (Fin.addCases (fun i : Fin n => .inr (i.castAdd C.size))
      (fun i : Fin n => .inl (i.castAdd C.size)))
    (fun j => .inl (j.natAdd n))

private def traceWord (C : Circuit) (source target : State n C) : Fin (n+n+C.size) → Bool :=
  Sum.elim source target ∘ tracePort n C

private theorem traceWord_inputs (C : Circuit) (X Y : State n C) (i : Fin (n+n)) :
    traceWord C X Y (i.castAdd C.size) = Fin.addCases (raw C Y) (raw C X) i := by
  induction i using Fin.addCases <;>
    simp only [traceWord,tracePort,Function.comp_apply,Fin.addCases_left,Fin.addCases_right,
      Sum.elim_inl,Sum.elim_inr,raw]

private theorem traceWord_gate (C : Circuit) (X Y : State n C) (j : Fin C.size) :
    traceWord C X Y (j.natAdd (n+n)) = X (j.natAdd n) := by
  simp only [traceWord,tracePort,Function.comp_apply,Fin.addCases_right,Sum.elim_inl]

private def traceClause (n : ℕ) (C : Circuit) (h : Fin (TraceFormula.clauseCount C)) :
    List (Ports n C × Bool) :=
  (List.finRange (TraceFormula.lengths (n+n) C h)).map fun j =>
    let l := TraceFormula.formula (n+n) C h j
    (tracePort n C l.1, l.2)

private def traceClauses (n : ℕ) (C : Circuit) : CNF (Ports n C) :=
  (List.finRange (TraceFormula.clauseCount C)).map (traceClause n C)

private def zeroClauses (n : ℕ) (C : Circuit) : CNF (Ports n C) :=
  (List.finRange n).map (fun i => [(Sum.inl (i.castAdd C.size), false)])

def edgeCNF (C : Circuit) (out : OutputLive n C) (i : Fin 2) : CNF (Ports n C) :=
  if i = 0 then [(tracePort n C ⟨C.output,out⟩,true)] :: traceClauses n C
  else zeroClauses n C

noncomputable def graph (C : Circuit) (out : OutputLive n C) : LayeredCutGraph (n+C.size) 2 := by
  classical
  exact ⟨fun _ => true, fun _ => true, fun i X Y => decide (Holds (Sum.elim X Y) (edgeCNF C out i))⟩

theorem edge_true_iff (C : Circuit) (out : OutputLive n C) (i : Fin 2) (X Y : State n C) :
    (graph C out).edge i X Y = true ↔ Holds (Sum.elim X Y) (edgeCNF C out i) := by
  simp [graph]

private theorem holds_cons {ι : Type} (x : ι → Bool) (D : List (ι × Bool)) (F : CNF ι) :
    Holds x (D :: F) ↔ (∃ l ∈ D, x l.1 = l.2) ∧ Holds x F := by
  simp only [Holds, List.mem_cons, or_imp, forall_and, forall_eq]

private theorem holds_traceClauses (C : Circuit) (X Y : State n C) :
    Holds (Sum.elim X Y) (traceClauses n C) ↔
      ∀ h : Fin (TraceFormula.clauseCount C), ∃ j : Fin (TraceFormula.lengths (n+n) C h),
        traceWord C X Y (TraceFormula.formula (n+n) C h j).1 =
          (TraceFormula.formula (n+n) C h j).2 := by
  constructor
  · intro holds h
    obtain ⟨l,member,yes⟩ := holds (traceClause n C h) (List.mem_map.mpr ⟨h,by simp,rfl⟩)
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp member
    exact ⟨j,yes⟩
  · intro holds D member
    obtain ⟨h,_,rfl⟩ := List.mem_map.mp member
    obtain ⟨j,yes⟩ := holds h
    exact ⟨_,List.mem_map.mpr ⟨j,by simp,rfl⟩,yes⟩

theorem edge_zero_true_iff (C : Circuit) (out : OutputLive n C) (X Y : State n C) :
    (graph C out).edge 0 X Y = true ↔
      traceWord C X Y ⟨C.output,out⟩ = true ∧
      ∀ h : Fin (TraceFormula.clauseCount C), ∃ j : Fin (TraceFormula.lengths (n+n) C h),
        traceWord C X Y (TraceFormula.formula (n+n) C h j).1 =
          (TraceFormula.formula (n+n) C h j).2 := by
  rw [edge_true_iff]
  change Holds (Sum.elim X Y) ([(tracePort n C ⟨C.output,out⟩,true)] :: traceClauses n C) ↔ _
  rw [holds_cons, holds_traceClauses]
  simp [traceWord]

theorem edge_one_true_iff (C : Circuit) (out : OutputLive n C) (Y Z : State n C) :
    (graph C out).edge 1 Y Z = true ↔ raw C Y = ZeroSinkCut.zeroWord := by
  rw [edge_true_iff,edgeCNF,ite_eq_right (show (1 : Fin 2) ≠ 0 by decide)]
  constructor
  · intro holds
    funext i
    have clause := holds [(Sum.inl (i.castAdd C.size),false)]
      (List.mem_map.mpr ⟨i,by simp,rfl⟩)
    obtain ⟨l,member,yes⟩ := clause
    obtain rfl := List.mem_singleton.mp member
    exact yes
  · intro zero D member
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp member
    exact ⟨(Sum.inl (i.castAdd C.size),false),by simp,congrFun zero i⟩

theorem edgeCNF_width (C : Circuit) (out : OutputLive n C) (i : Fin 2) :
    ∀ D ∈ edgeCNF C out i, D.length ≤ 3 := by
  intro D member
  unfold edgeCNF at member
  split at member
  · rcases List.mem_cons.mp member with rfl | fromTrace
    · simp
    · obtain ⟨h,_,rfl⟩ := List.mem_map.mp fromTrace
      simpa only [traceClause, List.length_map, List.length_finRange] using
        TraceFormula.lengths_le_three (n+n) C h
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp member
    simp

theorem edgeCNF_count (C : Circuit) (out : OutputLive n C) (i : Fin 2) :
    (edgeCNF C out i).length ≤ max (3*C.size+1) n := by
  unfold edgeCNF
  split
  · have count : (traceClauses n C).length = TraceFormula.clauseCount C := by
      simp only [traceClauses,List.length_map,List.length_finRange]
    rw [List.length_cons,count]
    change C.size*3+1 ≤ max (3*C.size+1) n
    rw [Nat.mul_comm C.size 3]
    exact le_max_left _ _
  · simp [zeroClauses]

private theorem computed_output (C : Circuit) (out : OutputLive n C)
    (W : Fin (n+n+C.size) → Bool) :
    TraceFormula.computedTrace (n+n) C W ⟨C.output,out⟩ =
      C.eval (List.ofFn (fun j : Fin (n+n) => W (j.castAdd C.size))) := rfl

section Transport

variable (C : Circuit) (out : OutputLive n C) (V : FiniteVerifier n n)
variable (fan : FanInTwo C) (back : ReadsBack (n+n) C)
variable (correct : ∀ y x, C.eval (List.ofFn (Fin.addCases y x)) = V y x)

include fan back correct in
theorem edge_zero_has_witness_iff (Y : State n C) :
    (∃ X, (graph C out).edge 0 X Y = true) ↔ ∃ x, V (raw C Y) x = true := by
  constructor
  · rintro ⟨X,edge⟩
    obtain ⟨on,valid⟩ := (edge_zero_true_iff C out X Y).mp edge
    let W := traceWord C X Y
    have computes := TraceFormula.satisfying_trace fan back W W ⟨fun _ _ => rfl,valid⟩
    have eval : TraceFormula.computedTrace (n+n) C W ⟨C.output,out⟩ = V (raw C Y) (raw C X) := by
      rw [computed_output]
      simp only [W,traceWord_inputs]
      exact correct _ _
    refine ⟨raw C X, ?_⟩
    change W ⟨C.output,out⟩ = true at on
    rwa [computes,eval] at on
  · rintro ⟨x,yes⟩
    let seed : Fin (n+n+C.size) → Bool := Fin.addCases (Fin.addCases (raw C Y) x) (fun _ => false)
    let W := TraceFormula.computedTrace (n+n) C seed
    let X : State n C := Fin.addCases x (fun j => W (j.natAdd (n+n)))
    have rawX : raw C X = x := by
      funext j
      simp only [raw,X,Fin.addCases_left]
    have same : traceWord C X Y = W := by
      funext j
      induction j using Fin.addCases with
      | left i =>
        rw [traceWord_inputs,rawX]
        change Fin.addCases (raw C Y) x i =
          TraceFormula.computedTrace (n+n) C seed (i.castAdd C.size)
        rw [(TraceFormula.computed_correct back seed).1 i]
        simp only [seed,Fin.addCases_left]
      | right j => simp only [traceWord_gate,X,Fin.addCases_right]
    refine ⟨X,(edge_zero_true_iff C out X Y).mpr ?_⟩
    rw [same]
    refine ⟨?_,(TraceFormula.satisfies_trace fan back seed).2⟩
    change TraceFormula.computedTrace (n+n) C seed ⟨C.output,out⟩ = true
    rw [computed_output]
    simp only [seed,Fin.addCases_left]
    exact (correct _ _).trans yes

private def middlePort (C : Circuit) (anchor : Fin n) : Fin (n+C.size) → Fin n :=
  Fin.addCases id (fun _ => anchor)

private theorem raw_extend (anchor : Fin n) (y : LayeredWord n) :
    raw C (y ∘ middlePort C anchor) = y := by
  funext j
  simp only [raw,Function.comp_apply,middlePort,Fin.addCases_left,id]

private def liftedCut (S : LayeredWord n → Bool) (i : Fin 3) (Y : State n C) : Bool :=
  match i.val with
  | 0 => true
  | 1 => S (raw C Y)
  | _ => false

include fan back correct

private theorem liftedCut_valid {S : LayeredWord n → Bool} (sep : ZeroSinkCut.Separates V S) :
    LayeredGraphCut (graph C out) (liftedCut C S) := by
  constructor
  · intros
    rfl
  · intros
    rfl
  · intro i X Y edge
    fin_cases i
    · obtain ⟨x,yes⟩ := (edge_zero_has_witness_iff C out V fan back correct Y).mp ⟨X,edge⟩
      apply Bool.le_iff_imp.mpr
      intro _
      exact sep.2 (raw C Y) x yes
    · have zero := (edge_one_true_iff C out X Y).mp edge
      change S (raw C X) ≤ false
      rw [zero,sep.1]

private theorem restrictedCut_separates (anchor : Fin n) {c : Fin 3 → State n C → Bool}
    (cut : LayeredGraphCut (graph C out) c) :
    ZeroSinkCut.Separates V (fun y => c 1 (y ∘ middlePort C anchor)) := by
  constructor
  · apply Bool.eq_false_of_not_eq_true
    intro yes
    let middle : State n C := ZeroSinkCut.zeroWord ∘ middlePort C anchor
    let sink : State n C := ZeroSinkCut.zeroWord
    have edge := (edge_one_true_iff C out middle sink).mpr (raw_extend C anchor _)
    have next := Bool.le_iff_imp.mp (cut.step 1 edge) yes
    exact Bool.false_ne_true ((cut.rejects sink rfl).symm.trans next)
  · intro y x yes
    let middle := y ∘ middlePort C anchor
    have rawMiddle : raw C middle = y := raw_extend C anchor y
    obtain ⟨X,edge⟩ := (edge_zero_has_witness_iff C out V fan back correct middle).mpr
      ⟨x,by rwa [rawMiddle]⟩
    exact Bool.le_iff_imp.mp (cut.step 0 edge) (cut.accepts X rfl)

theorem safe_iff (anchor : Fin n) :
    (¬ (graph C out).HasFullPath) ↔ ¬ (ZeroSinkCut.graph V).HasFullPath := by
  rw [← layeredGraphCut_exists_iff, ← layeredGraphCut_exists_iff]
  constructor
  · rintro ⟨c,cut⟩
    exact ⟨_,ZeroSinkCut.cutOfSeparator_valid V (restrictedCut_separates C out V fan back correct anchor cut)⟩
  · rintro ⟨c,cut⟩
    exact ⟨_,liftedCut_valid C out V fan back correct (ZeroSinkCut.middle_separates V cut)⟩

theorem compiledCut_iff (anchor : Fin n) (positive : 1 ≤ s) :
    (∃ c, LayeredGraphCut (graph C out) c ∧ ∀ i, Cb (Fin (n+C.size)) s (c i)) ↔
      (∃ c, LayeredGraphCut (ZeroSinkCut.graph V) c ∧ ∀ i, Cb (Fin n) s (c i)) := by
  rw [ZeroSinkCut.compiledCut_iff V positive]
  constructor
  · rintro ⟨c,cut,small⟩
    exact ⟨_,Cmp.sel (middlePort C anchor) (small 1),
      restrictedCut_separates C out V fan back correct anchor cut⟩
  · rintro ⟨S,small,sep⟩
    refine ⟨_,liftedCut_valid C out V fan back correct sep,?_⟩
    intro i
    fin_cases i
    · exact (Cb.const true).mono positive
    · exact Cmp.sel (fun j : Fin n => j.castAdd C.size) small
    · exact (Cb.const false).mono positive

end Transport

private theorem cb_to_tape (positive : 0<n) (V : FiniteVerifier n n)
    (compiled : Cb (Fin n ⊕ Fin n) g (verifierCircuit V)) :
    ∃ C : Circuit, C.size ≤ g ∧ OutputLive n C ∧
      FanInTwo C ∧ ReadsBack (n+n) C ∧ ∀ y x, C.eval (List.ofFn (Fin.addCases y x)) = V y x := by
  let place : Fin n ⊕ Fin n → Fin (n+n) := Sum.elim (fun i => i.castAdd n) (fun i => i.natAdd n)
  have ord : Cb (Fin (n+n)) g
      (fun W => V (fun i => W (i.castAdd n)) (fun i => W (i.natAdd n))) := Cmp.sel place compiled
  obtain ⟨gs,out,good,bound,live,sound⟩ :=
    ord (n+n) [] (by simp [Good]) (by simp; omega) Fin.val (fun i => i.isLt)
  let C : Circuit := ⟨gs,out ()⟩
  have good' : Good (n+n) gs := by simpa only [List.nil_append] using good
  refine ⟨C,bound,?_,good'.1,good'.2,?_⟩
  · simpa only [OutputLive,C,Circuit.size,List.length_nil,Nat.add_zero] using live ()
  · intro y x
    let W : Fin (n+n) → Bool := Fin.addCases y x
    have read (i : Fin (n+n)) : val [] (List.ofFn W) i.val = W i := by
      simp [val,run,List.getD_eq_getElem?_getD,i.isLt]
    change val gs (List.ofFn W) (out ()) = V y x
    simpa only [List.nil_append,read,W,Fin.addCases_left,Fin.addCases_right] using
      sound (List.ofFn W) (by simp) ()

/-- Explicit Tseitin edges preserve every positive cut budget exactly.
The padded inputs of the middle layer can all read one raw input. -/
theorem exists_graph_of_cb (positive : 0<n) (V : FiniteVerifier n n)
    (compiled : Cb (Fin n ⊕ Fin n) g (verifierCircuit V)) :
    ∃ (m : ℕ) (G : LayeredCutGraph m 2) (clauses : Fin 2 → CNF (Fin m ⊕ Fin m)),
      m ≤ n+g ∧
      (∀ i, (clauses i).length ≤ max (3*g+1) n) ∧
      (∀ i D, D ∈ clauses i → D.length ≤ 3) ∧
      (∀ i X Y, G.edge i X Y = true ↔ Holds (Sum.elim X Y) (clauses i)) ∧
      (∀ X, G.start X = true) ∧ (∀ X, G.finish X = true) ∧
      ((¬ G.HasFullPath) ↔ ¬ (ZeroSinkCut.graph V).HasFullPath) ∧
      ∀ k, 1 ≤ k →
        ((∃ c, LayeredGraphCut G c ∧ ∀ i, Cb (Fin m) k (c i)) ↔
         (∃ c, LayeredGraphCut (ZeroSinkCut.graph V) c ∧ ∀ i, Cb (Fin n) k (c i))) := by
  obtain ⟨C,bound,out,fan,back,correct⟩ := cb_to_tape positive V compiled
  let anchor : Fin n := ⟨0,positive⟩
  refine ⟨n+C.size,graph C out,edgeCNF C out,Nat.add_le_add_left bound _,
    ?_,edgeCNF_width C out,edge_true_iff C out,fun _ => rfl,fun _ => rfl,
    safe_iff C out V fan back correct anchor,?_⟩
  · intro i
    exact (edgeCNF_count C out i).trans (max_le_max_right n (by omega))
  · intro k positiveBudget
    exact compiledCut_iff C out V fan back correct anchor positiveBudget

end PEqualNP.ResolutionCover.SliceComparator.ZeroSinkTrace3CNF
