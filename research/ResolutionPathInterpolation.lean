import PEqualNP.Defs.ProofComplexity
import Mathlib.Data.List.OfFn

namespace PEqualNP.ProofComplexity.PathInterpolation

open scoped Classical

variable {V : Type} [DecidableEq V] {A T B : Set (Clause V)}

def occurs (F : Set (Clause V)) : Set V := {v | ∃ C ∈ F, ∃ b, (v,b) ∈ C}

omit [DecidableEq V] in
private theorem occurs_mono {F G : Set (Clause V)} (incl : F ⊆ G) : occurs F ⊆ occurs G := by
  rintro v ⟨C,mem,b,lit⟩
  exact ⟨C,incl mem,b,lit⟩

def localVars (A T B : Set (Clause V)) (moved : Bool) : Set V :=
  if moved then occurs (A ∪ T) \ occurs B else occurs A \ occurs (T ∪ B)

def changedVars (A T B : Set (Clause V)) : Set V :=
  localVars A T B true \ localVars A T B false

omit [DecidableEq V] in
theorem localVars_mono (A T B : Set (Clause V)) : localVars A T B false ⊆ localVars A T B true := by
  intro v mem
  change v ∈ occurs A ∧ v ∉ occurs (T ∪ B) at mem
  change v ∈ occurs (A ∪ T) ∧ v ∉ occurs B
  exact ⟨occurs_mono Set.subset_union_left mem.1,
    fun right => mem.2 (occurs_mono Set.subset_union_right right)⟩

def projectedSat (S : Set V) (x : V → Bool) (C : Clause V) : Prop :=
  ∃ l ∈ C, l.1 ∈ S ∧ x l.1 = l.2

omit [DecidableEq V] in
private theorem projectedSat_weaken {S : Set V} {x : V → Bool} {C D : Clause V}
    (h : projectedSat S x C) (incl : C ⊆ D) : projectedSat S x D := by
  obtain ⟨l,mem,inside,value⟩ := h
  exact ⟨l,incl mem,inside,value⟩

private theorem projectedSat_erase {S : Set V} {x : V → Bool} {C : Clause V}
    {l : Literal V} (h : projectedSat S x C) (avoid : ¬ (l.1 ∈ S ∧ x l.1 = l.2)) :
    projectedSat S x (C.erase l) := by
  obtain ⟨u,mem,inside,value⟩ := h
  refine ⟨u,Finset.mem_erase.mpr ⟨?_,mem⟩,inside,value⟩
  rintro rfl
  exact avoid ⟨inside,value⟩

/-- Each resolution step has two references to earlier proof lines. -/
inductive Rule (V : Type) (j : ℕ) where
  | axiomA
  | axiomT
  | axiomB
  | resolve (pivot : V) (left right : Fin j)

def Rule.Valid {j : ℕ} (rule : Rule V j) (prior : Fin j → Clause V) (C : Clause V)
    (A T B : Set (Clause V)) : Prop :=
  match rule with
  | .axiomA => C ∈ A
  | .axiomT => C ∈ T
  | .axiomB => C ∈ B
  | .resolve v a b => (v,true) ∈ prior a ∧ (v,false) ∈ prior b ∧
      C = (prior a).erase (v,true) ∪ (prior b).erase (v,false)

def parent {s : ℕ} (g : Fin s) (i : Fin g.val) : Fin s := ⟨i.val,i.isLt.trans g.isLt⟩

@[simp] theorem parent_val {s : ℕ} (g : Fin s) (i : Fin g.val) : (parent g i).val = i.val := rfl

structure Trace (A T B : Set (Clause V)) (s : ℕ) where
  clause : Fin s → Clause V
  rule : (g : Fin s) → Rule V g.val
  valid : ∀ g, (rule g).Valid (fun i => clause (parent g i)) (clause g) A T B

/-- The interpolating circuit shares the two predecessor references of its proof line. -/
inductive LabelGate (V : Type) (j : ℕ) where
  | truth
  | projection (C : Clause V)
  | join (useOr : Bool) (left right : Fin j)

namespace Trace

variable {s : ℕ} (D : Trace A T B s)

/-- McMillan's labels for the partition before or after moving the transition. -/
noncomputable def gate (moved : Bool) (g : Fin s) : LabelGate V g.val := by
  classical
  let projected := (D.clause g).filter fun l => l.1 ∉ localVars A T B moved
  exact match D.rule g with
    | .axiomA => .projection projected
    | .axiomT => if moved then .projection projected else .truth
    | .axiomB => .truth
    | .resolve v a b => .join (decide (v ∈ localVars A T B moved)) a b

def label (D : Trace A T B s) (moved : Bool) (x : V → Bool) (g : Fin s) : Prop :=
  match D.gate moved g with
  | .truth => True
  | .projection C => ClauseSat x C
  | .join any a b =>
    if any then label D moved x (parent g a) ∨ label D moved x (parent g b)
    else label D moved x (parent g a) ∧ label D moved x (parent g b)
termination_by g.val
decreasing_by all_goals first | exact a.isLt | exact b.isLt

omit [DecidableEq V] in
private theorem project_clause {x : V → Bool} {C : Clause V} {L : Set V}
    [∀ l : Literal V, Decidable (l.1 ∉ L)] :
    ClauseSat x (C.filter fun l => l.1 ∉ L) ↔ projectedSat Lᶜ x C := by
  constructor
  · rintro ⟨l,kept,value⟩
    exact ⟨l,(Finset.mem_filter.mp kept).1,(Finset.mem_filter.mp kept).2,value⟩
  · rintro ⟨l,mem,inside,value⟩
    exact ⟨l,Finset.mem_filter.mpr ⟨mem,inside⟩,value⟩

private theorem label_axiomA {g : Fin s} (step : D.rule g = .axiomA) (moved : Bool)
    (x : V → Bool) : D.label moved x g ↔ projectedSat (localVars A T B moved)ᶜ x (D.clause g) := by
  rw [label,gate,step]
  exact project_clause

private theorem label_axiomT_old {g : Fin s} (step : D.rule g = .axiomT) (x : V → Bool) :
    D.label false x g := by
  simp [label,gate,step]

private theorem label_axiomT_new {g : Fin s} (step : D.rule g = .axiomT) (x : V → Bool) :
    D.label true x g ↔ projectedSat (localVars A T B true)ᶜ x (D.clause g) := by
  rw [label,gate,step]
  exact project_clause

private theorem label_axiomB {g : Fin s} (step : D.rule g = .axiomB) (moved : Bool)
    (x : V → Bool) : D.label moved x g := by
  simp [label,gate,step]

private theorem label_resolve (moved : Bool) (x : V → Bool) {g : Fin s} {v : V}
    {a b : Fin g.val} (step : D.rule g = .resolve v a b) :
    D.label moved x g ↔
      (if v ∈ localVars A T B moved then
        D.label moved x (parent g a) ∨ D.label moved x (parent g b)
      else D.label moved x (parent g a) ∧ D.label moved x (parent g b)) := by
  classical
  rw [label,gate,step]
  by_cases localPivot : v ∈ localVars A T B moved <;> simp [localPivot]

omit [DecidableEq V] in
private theorem retain_or_move {L L' : Set V} {C : Clause V} {x : V → Bool}
    (h : projectedSat Lᶜ x C) : projectedSat (L')ᶜ x C ∨ projectedSat (L' \ L) x C := by
  classical
  obtain ⟨l,mem,old,value⟩ := h
  by_cases now : l.1 ∈ L'
  · exact Or.inr ⟨l,mem,⟨now,old⟩,value⟩
  · exact Or.inl ⟨l,mem,now,value⟩

private theorem adjacent_resolve {L L' : Set V} (grows : L ⊆ L') {v : V} {x : V → Bool}
    {C E : Clause V} {oldLeft oldRight newLeft newRight : Prop}
    (left : oldLeft → newLeft ∨ projectedSat (L' \ L) x C)
    (right : oldRight → newRight ∨ projectedSat (L' \ L) x E) :
    (if v ∈ L then oldLeft ∨ oldRight else oldLeft ∧ oldRight) →
      (if v ∈ L' then newLeft ∨ newRight else newLeft ∧ newRight) ∨
        projectedSat (L' \ L) x (C.erase (v,true) ∪ E.erase (v,false)) := by
  classical
  have keepLeft (avoid : ¬ (v ∈ L' \ L ∧ x v = true)) (sat : projectedSat (L' \ L) x C) :
      projectedSat (L' \ L) x (C.erase (v,true) ∪ E.erase (v,false)) :=
    projectedSat_weaken (projectedSat_erase (l:=(v,true)) sat avoid) Finset.subset_union_left
  have keepRight (avoid : ¬ (v ∈ L' \ L ∧ x v = false)) (sat : projectedSat (L' \ L) x E) :
      projectedSat (L' \ L) x (C.erase (v,true) ∪ E.erase (v,false)) :=
    projectedSat_weaken (projectedSat_erase (l:=(v,false)) sat avoid) Finset.subset_union_right
  by_cases oldLocal : v ∈ L
  · have newLocal := grows oldLocal
    simp only [oldLocal,newLocal,ite_true]
    rintro (yes | yes)
    · rcases left yes with good | sat
      · exact Or.inl (Or.inl good)
      · exact Or.inr (keepLeft (fun h => h.1.2 oldLocal) sat)
    · rcases right yes with good | sat
      · exact Or.inl (Or.inr good)
      · exact Or.inr (keepRight (fun h => h.1.2 oldLocal) sat)
  · by_cases newLocal : v ∈ L'
    · simp only [oldLocal,newLocal,ite_false,ite_true]
      rintro ⟨yesLeft,yesRight⟩
      rcases left yesLeft with goodLeft | satLeft
      · exact Or.inl (Or.inl goodLeft)
      rcases right yesRight with goodRight | satRight
      · exact Or.inl (Or.inr goodRight)
      cases value : x v with
      | false => exact Or.inr (keepLeft (fun h => by simp [value] at h) satLeft)
      | true => exact Or.inr (keepRight (fun h => by simp [value] at h) satRight)
    · simp only [oldLocal,newLocal,ite_false]
      rintro ⟨yesLeft,yesRight⟩
      rcases left yesLeft with goodLeft | satLeft
      · rcases right yesRight with goodRight | satRight
        · exact Or.inl ⟨goodLeft,goodRight⟩
        · exact Or.inr (keepRight (fun h => newLocal h.1.1) satRight)
      · exact Or.inr (keepLeft (fun h => newLocal h.1.1) satLeft)

theorem fin_induction {P : Fin s → Prop}
    (step : ∀ i : Fin s, (∀ j : Fin s, j.val < i.val → P j) → P i) (i : Fin s) : P i := by
  have aux (k : ℕ) : ∀ hk : k < s, P ⟨k,hk⟩ := by
    induction k using Nat.strong_induction_on with
    | ind k smaller =>
      intro hk
      exact step ⟨k,hk⟩ (fun j early => smaller j.val early j.isLt)
  exact aux i.val i.isLt

/-- At an adjacent partition, each proof line can additionally use a
satisfied literal of that line whose variable has just become left-local. -/
theorem adjacent (x : V → Bool) (transition : Satisfies x T) (g : Fin s) :
    D.label false x g → D.label true x g ∨ projectedSat (changedVars A T B) x (D.clause g) := by
  classical
  refine fin_induction
    (P:=fun j => D.label false x j → D.label true x j ∨ projectedSat (changedVars A T B) x (D.clause j))
    ?_ g
  intro g earlier
  have valid := D.valid g
  cases step : D.rule g with
  | axiomA =>
    intro old
    rcases retain_or_move ((D.label_axiomA step false x).mp old) with new | moved
    · exact Or.inl ((D.label_axiomA step true x).mpr new)
    · exact Or.inr moved
  | axiomT =>
    rw [step] at valid
    intro _
    obtain ⟨l,mem,value⟩ := transition (D.clause g) valid
    have wasRight : l.1 ∈ occurs (T ∪ B) := ⟨D.clause g,Or.inl valid,l.2,mem⟩
    have nonlocal : l.1 ∉ localVars A T B false := fun old => old.2 wasRight
    have sat : projectedSat (localVars A T B false)ᶜ x (D.clause g) := ⟨l,mem,nonlocal,value⟩
    rcases retain_or_move sat with new | moved
    · exact Or.inl ((D.label_axiomT_new step x).mpr new)
    · exact Or.inr moved
  | axiomB => exact fun _ => Or.inl (D.label_axiomB step true x)
  | resolve v a b =>
    rw [step] at valid
    change _ ∧ _ ∧ D.clause g = _ at valid
    rw [D.label_resolve false x step,D.label_resolve true x step,valid.2.2]
    exact adjacent_resolve (v:=v) (localVars_mono A T B)
      (earlier (parent g a) a.isLt) (earlier (parent g b) b.isLt)

theorem adjacent_output {g : Fin s} (empty : D.clause g = ∅) (x : V → Bool)
    (transition : Satisfies x T) (previous : D.label false x g) : D.label true x g := by
  rcases D.adjacent x transition g previous with next | residual
  · exact next
  · obtain ⟨_,mem,_⟩ := residual
    simp [empty] at mem

/-- Identical gate tables have identical labels even when their source clauses
are assigned to partitions in different ways. -/
theorem label_congr {A' T' B' : Set (Clause V)} (E : Trace A' T' B' s)
    {u v : Bool} (same : ∀ g, D.gate u g = E.gate v g) (x : V → Bool) (g : Fin s) :
    D.label u x g ↔ E.label v x g := by
  refine fin_induction (P:=fun j => D.label u x j ↔ E.label v x j) ?_ g
  intro g earlier
  rw [label.eq_def D u x g,label.eq_def E v x g,same g]
  cases E.gate v g with
  | truth => rfl
  | projection _ => rfl
  | join useOr a b =>
    have left := earlier (parent g a) a.isLt
    have right := earlier (parent g b) b.isLt
    cases useOr <;> simp [left,right]

end Trace

end PEqualNP.ProofComplexity.PathInterpolation
